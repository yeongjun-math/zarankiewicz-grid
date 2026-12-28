"""Replay the Grid and PlaneCompletion parts of each proof graph in lake env."""

import subprocess
import sys
from pathlib import Path


MODULES = """
open Lean
run_cmd
  for m in (← getEnv).header.moduleNames do
    if (`Grid).isPrefixOf m || (`PlaneCompletion).isPrefixOf m then
      IO.println s!"{m}"
"""

EDGES = r"""
open Lean
run_cmd
  let env ← getEnv
  let owner := fun (n : Name) => do
    let i ← env.getModuleIdxFor? n
    let m := env.header.moduleNames[i]!
    guard ((`Grid).isPrefixOf m || (`PlaneCompletion).isPrefixOf m)
    return m
  for (n, ci) in env.constants do
    let some m := owner n | continue
    if ci.isAxiom || ci.isUnsafe then throwError "Untrusted declaration {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    let refs := ci.getUsedConstantsAsSet.toList.filter fun k => (owner k).isSome
    IO.println s!"{m}\t{n}\t{axs}\t{String.intercalate " " (refs.map toString)}"
"""


def inspect(out, label, roots):
    def lean(step, imports, body):
        path = out / f"{label}-{step}.lean"
        header = "module\nimport Lean\n" + "".join(f"import all {m}\n" for m in imports)
        path.write_text(header + body, encoding="utf-8")
        with path.with_suffix(".tsv").open("wb") as log:
            subprocess.run(["lean", "-DwarningAsError=true", str(path)], stdout=log, check=True)
        return path.with_suffix(".tsv").read_text(encoding="utf-8").splitlines()

    # Open every module explicitly, including the private import of the author code.
    modules = lean("modules", roots, MODULES)
    if len(set(modules)) != len(modules):
        raise ValueError(f"Duplicate modules in {label}")
    if label in ("solo", "yan"):
        blocked = ("Grid.Davies", "Grid.Long", "PlaneCompletion", "Grid.Classes",
                   "Grid.Main.CorollaryA", "Grid.Main.Results")
        if len(modules) != (68 if label == "solo" else 69) or any(
                m.startswith(blocked) for m in modules):
            raise ValueError(f"Unexpected imports for {roots}")
    elif (sum(m.split(".")[0] == "Grid" for m in modules) != 114 or
          sum(m.startswith("PlaneCompletion.") for m in modules) != 43):
        raise ValueError("Incomplete Grid and PlaneCompletion import graph")

    graph, owners = {}, {}
    for row in lean("graph", modules, EDGES):
        module, name, _, refs = row.split("\t")
        if module not in modules or name in graph:
            raise ValueError(f"Unexpected declaration {module} {name}")
        graph[name] = set(refs.split())
        owners[name] = module
    if not set().union(*graph.values()) <= graph.keys():
        raise ValueError("Unresolved proof reference")
    return graph, owners


def closure(graph, root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name] - seen)
    return seen


def check(solo, yan, full, owners):
    """Check the two independent imports and distinguish direct from transitive uses."""
    author = {n for n, m in owners.items() if m.startswith("PlaneCompletion.")}
    if (len(solo), len(yan), len(full) - len(author), len(author)) != (1328, 1335, 2292, 1177):
        raise ValueError("Changed declaration inventory")
    dv1, dv2 = "Grid.Davies.dv1", "Grid.Davies.dv2minus"
    upper = "PlaneCompletion.Recovery.oneSidedUpper"
    equality = "PlaneCompletion.Recovery.affineEquality"
    third = "PlaneCompletion.oneSidedCompletion"
    long_row = "Grid.Classes.LongType.of_row"
    unbounded = "Grid.Classes.LongType.of_unbounded"
    modified = "Grid.Classes.ModifiedType.of_failure"
    insert = "Grid.exists_capped_insert"
    criterion = "Grid.completes_iff_max"
    chain = [dv1, upper, "PlaneCompletion.Recovery.oneSidedDichotomy",
             "PlaneCompletion.Recovery.oneSidedThreshold", "PlaneCompletion.Recovery.allColumns", third]
    direct = {
        "Grid.Class3": {unbounded, modified},
        "Grid.Class3_cases": {unbounded, modified},
        "Grid.Class3_iff": {"Grid.Class3"},
        unbounded: {long_row},
        long_row: {dv1, dv2, "Grid.Classes.cut_long_row"},
        dv2: {dv1, equality},
        "Grid.Yan93": {"Grid.CapTerminal", insert},
        insert: {criterion, "Grid.k_mul_n", "Grid.Completes.card_sdiff",
                 "Grid.Free.mono", "Grid.Completes.bounded"},
    }
    for a, b in zip(chain, chain[1:]):
        direct[a] = {b}
    for name, required in direct.items():
        missing = required - full[name]
        if missing:
            raise ValueError(f"{name} missing direct references {missing}")

    for name, module in owners.items():
        if module not in ("Grid.Main.Criterion", "Grid.Main.Yan"):
            continue
        independent = solo if module == "Grid.Main.Criterion" else yan
        paths = closure(full, name)
        if paths != closure(independent, name) or any(
                owners[n].startswith(("Grid.Davies", "Grid.Long", "PlaneCompletion",
                                      "Grid.Classes", "Grid.Main.CorollaryA", "Grid.Main.Results"))
                for n in paths):
            raise ValueError(f"Unexpected proof dependencies for {name}")

    # Detect even a new path to the author code that bypasses the two bridges.
    expected = {"Grid.Class3", "Grid.Class3_iff", "Grid.Class3_cases", unbounded, long_row}
    via_author = set()
    for name, module in owners.items():
        if not module.startswith("Grid.Classes."):
            continue
        paths = closure(full, name)
        if any(owners[n].startswith("PlaneCompletion.") for n in paths):
            via_author.add(name)
            if not {dv1, dv2, upper, equality, third} <= paths:
                raise ValueError(f"Unexpected author dependency for {name}")
    if via_author != expected:
        raise ValueError(f"Changed Classes dependencies: {via_author ^ expected}")
    # Remove just these two direct edges in memory. All five closures must now
    # be disjoint from the author project, even if the old paths still exist.
    cut = full.copy()
    cut[long_row] = full[long_row] - {dv1, dv2}
    for name in expected:
        if closure(cut, name) & author:
            raise ValueError(f"Additional author dependency for {name}")
    paths = closure(full, "Grid.Class3")
    if paths & {"Grid.Boundary", "Grid.CB", "Grid.LongPlane", "Grid.XPlane", "Grid.Yan93"}:
        raise ValueError("Unexpected dependency of the classification")
    proofs = {"Grid.BCore", "Grid.XShape", "Grid.Forced", "Grid.Bounded.exception_of_failure",
              "Grid.SplitData.free_merged", "Grid.SplitData.regular_merged",
              "Grid.Long.Square.regroup_rows"}
    if not proofs <= paths:
        raise ValueError(f"Missing classification dependencies: {proofs - paths}")

    targets = ["Grid." + n for n in ("BCore", "Forced", "LongLimit", "LongPlane",
                                      "XPlane", "PlaneWitness", "not_good_of_hasPlane")]
    targets += [dv1, dv2, upper, equality, third, criterion, insert, unbounded, modified]
    if not set(targets) <= full.keys():
        raise ValueError("Missing dependency target")
    print("theorem", "reachable", *targets, sep="\t")
    def show(name):
        deps = closure(full, name)
        print(name, len(deps), *(int(n in deps) for n in targets), sep="\t")

    for family in ("Criterion", "CAunique", "CA", "Boundary", "good{}_of_not_hasPlane", "CB"):
        for suffix in ("", "7", "12"):
            name = "Grid." + (family.format(suffix) if "{}" in family else family + suffix)
            show(name)
    for name in (criterion, "Grid.CapTerminal", insert, "Grid.Yan93",
                 "Grid.Class3", "Grid.Class3_iff", "Grid.Class3_cases",
                 unbounded, long_row, modified):
        show(name)
    for suffix in ("exclusive", "sound", "RegularType.iff_completion", "RegularType.result",
                   "LongType.result", "LongType.iff_plane", "ModifiedType.result",
                   "ModifiedType.iff_split", "Frame.free_iff_plans", "IsCut.construct",
                   "Edit.construct", "Restoration.zero", "Restoration.reconstruct"):
        show("Grid.Classes." + suffix)


def main(out):
    solo, _ = inspect(out, "solo", ["Grid.Main.Criterion"])
    yan, _ = inspect(out, "yan", ["Grid.Main.Yan"])
    full, owners = inspect(out, "full", ["Grid", "Grid.Davies.Bridge"])
    check(solo, yan, full, owners)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
