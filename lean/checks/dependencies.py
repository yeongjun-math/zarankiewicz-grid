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
    if label == "solo":
        if len(modules) != 68 or any(m.startswith(("Grid.Davies", "Grid.Long", "PlaneCompletion"))
                                    for m in modules):
            raise ValueError("Unexpected imports for Criterion")
    elif len(modules) != 137:
        raise ValueError("Incomplete Grid and PlaneCompletion import graph")

    graph = {}
    for row in lean("graph", modules, EDGES):
        module, name, _, refs = row.split("\t")
        if module not in modules or name in graph:
            raise ValueError(f"Unexpected declaration {module} {name}")
        graph[name] = set(refs.split())
    if not set().union(*graph.values()) <= graph.keys():
        raise ValueError("Unresolved proof reference")
    return graph


def closure(graph, root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name] - seen)
    return seen


def main(out):
    solo = inspect(out, "solo", ["Grid.Main.Criterion"])
    full = inspect(out, "full", ["Grid", "Grid.Davies.Bridge"])
    dv1, dv2 = "Grid.Davies.dv1", "Grid.Davies.dv2minus"
    upper = "PlaneCompletion.Recovery.oneSidedUpper"
    equality = "PlaneCompletion.Recovery.affineEquality"
    if upper not in full[dv1] or not {dv1, equality} <= full[dv2]:
        raise ValueError("The direct Davies bridge references changed")

    targets = ["Grid." + n for n in ("BCore", "Forced", "LongLimit", "LongPlane",
                                      "XPlane", "PlaneWitness", "not_good_of_hasPlane")]
    targets += [dv1, dv2, upper, equality]
    if not set(targets) <= full.keys():
        raise ValueError("Missing dependency target")
    print("theorem", "reachable", *targets, sep="\t")
    for family in ("Criterion", "CAunique", "CA", "Boundary", "good{}_of_not_hasPlane", "CB"):
        for suffix in ("", "7", "12"):
            name = "Grid." + (family.format(suffix) if "{}" in family else family + suffix)
            deps = closure(full, name)
            if family == "Criterion" and deps != closure(solo, name):
                raise ValueError(f"Different proof closure for {name}")
            print(name, len(deps), *(int(n in deps) for n in targets), sep="\t")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
