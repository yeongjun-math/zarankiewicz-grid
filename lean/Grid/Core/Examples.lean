module

public import Grid.Core.Path
public import Grid.Core.Split

public section

namespace Grid.Examples

theorem order7 :
    (k 7, N 7, n 7, P 7, k 7 * n 7) = (8, 57, 58, 456, 464) ∧
    P 7 + 4 = 460 ∧ P 7 + 3 = 459 ∧
    k 7 * n 7 = 460 + (7 - 3) ∧ k 7 * n 7 = 459 + (7 - 2) := by decide

theorem order12 :
    (k 12, N 12, n 12, P 12, k 12 * n 12) = (13, 157, 158, 2041, 2054) ∧
    P 12 + 4 = 2045 ∧ P 12 + 3 = 2044 ∧
    k 12 * n 12 = 2045 + (12 - 3) ∧ k 12 * n 12 = 2044 + (12 - 2) := by decide

theorem signedDegree :
    u 1 ({(0, 0), (0, 1), (0, 2)} : Board (n 1)) 0 = -1 := by decide

theorem swapCell :
    ((2, 1) : Fin 3 × Fin 2) ∈ transpose ({(1, 2)} : Inc (Fin 2) (Fin 3)) := by
  decide

theorem corner :
    let A : Board 3 := {(0, 1), (1, 1), (1, 0)}
    kappa A 0 0 = 1 ∧ (0, 0) ∉ Z A ∧ (0, 1) ∉ Z A ∧ (2, 2) ∈ Z A := by
  decide

end Grid.Examples
