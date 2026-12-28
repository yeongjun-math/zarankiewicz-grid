module

public import Grid.Long.Plane
import Grid.Davies.Bridge

/-! The two long-axis conclusions with their respective external inputs discharged. -/

public section
namespace Grid

variable {q : ℕ} {A : Board (n q)}

/-- Beyond the boundary both axes must be bounded. -/
theorem LongLimit (hq : 7 ≤ q) (hf : Free A) (he : P q + 3 ≤ e A)
    (hu : ¬ Bounded (k q) A) : e A = P q + 3 :=
  Long.limit_of_dv1 hq (Davies.dv1 hq) hf he hu

/-- A long axis at or above the boundary forces a plane of order q. -/
theorem LongPlane (hq : 7 ≤ q) (hf : Free A) (he : P q + 3 ≤ e A)
    (hu : ¬ Bounded (k q) A) : HasPlane q :=
  Long.plane_of_bounds hq (Davies.dv1 hq) (Davies.dv2minus hq) hf he hu

end Grid
