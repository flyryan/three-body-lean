module

public import ThreeBody.SpaceSearchRun

/-! # Read centered positions from rational roots and mass fractions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

abbrev Point := Fin 3 → ℚ
abbrev Positions := Bodies Point

def rootAt (x : Vector) (j : Fin 3) (k : Fin 4) : ℚ :=
  (x (.inr 1))⁻¹ * x (.inl (0,j,k))

def gapAt (x : Vector) (j : Fin 3) : Point :=
  let u := rootAt x j
  ![u 2 * u 0 + u 3 * u 1 + u 0 * u 2 + u 1 * u 3,
    -u 3 * u 0 + u 2 * u 1 + u 1 * u 2 - u 0 * u 3,
    u 0 * u 0 + u 1 * u 1 - u 2 * u 2 - u 3 * u 3]

def recenter (f g : ℚ) (x y : Point) : Positions :=
  let c : Point := fun i => f*x i + g*y i
  (fun i => -c i, fun i => x i - c i, fun i => y i - c i)

def positions (o : Oracle) (b : Box) (f g : ℚ) : Positions :=
  let v := midVector o b
  recenter f g (gapAt v 0) (fun i => -gapAt v 2 i)

noncomputable def point (x : Point) : E := WithLp.toLp 2 (fun i => (x i:ℝ))

noncomputable def realize (p : Positions) : Bodies E :=
  (point p.1,point p.2.1,point p.2.2)

noncomputable def rawPhase (v : Sphere) : Phase := (v.2.2)⁻¹ • v.1

lemma point_gap (x : Vector) (j : Fin 3) :
    point (gapAt x j) = Q ((lift x).2.2⁻¹ • take (lift x) 0 j) := by
  have h (i : Fin 4) : (rootAt x j i : ℝ) =
      ((lift x).2.2⁻¹ • take (lift x) 0 j : U) i := by
    simp only [rootAt,Rat.cast_mul,Rat.cast_inv,PiLp.smul_apply,smul_eq_mul,
      ← lift_height,← lift_sample,sample]
  ext i
  fin_cases i <;>
    simp [point,gapAt,Q,L,h]

lemma realize_recenter (f g : ℚ) (x y : Point) :
    realize (recenter f g x y) =
      let c := (f:ℝ) • point x + (g:ℝ) • point y
      (-c, point x - c, point y - c) := by
  ext <;> simp [realize,recenter,point]

lemma realize_positions (o : Oracle) (b : Box) (f g : ℚ) :
    realize (positions o b f g) =
      let p := rawPhase (lift (midVector o b))
      let c := (f:ℝ) • Q p.1.1 + (g:ℝ) • (-Q p.1.2.2)
      (-c, Q p.1.1 - c, -Q p.1.2.2 - c) := by
  have hn (x : Point) : point (fun i => -x i) = -point x := by
    ext
    simp [point]
  simp only [positions,realize_recenter,hn,point_gap]
  rfl

end Search

end ThreeBody.Space
