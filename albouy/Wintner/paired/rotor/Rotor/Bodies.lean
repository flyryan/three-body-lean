module

public import Rotor.Momentum

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- In a half-turn the two outer transverse vectors cancel. In a reflection
they coincide. The effective mass is different in the two cases. -/
def inertia (m : ι → ℝ) (e : Fin 4 ≃ ι) (b : Bool) :=
  if b then 2 * m (e 0) * m (e 2) / (m (e 0)+m (e 2))
  else 2 * m (e 2)

lemma inertia_pos (e : Fin 4 ≃ ι) (b : Bool) (hm : ∀ i,0<m i) :
    0 < inertia m e b := by
  have := hm (e 0)
  have := hm (e 2)
  unfold inertia
  split <;> positivity

def axisPart (d X : V ℝ) := (X ⬝ᵥ d) • d
def radial (d X : V ℝ) := X - axisPart d X
def depth (e : Fin 4 ≃ ι) (d : V ℝ) (x : Four.Row ι ℝ) :=
  (x (e 1)-x (e 0)) ⬝ᵥ d
def far (e : Fin 4 ≃ ι) (d : V ℝ) (x : Four.Row ι ℝ) := edge e x ⬝ᵥ d
def arm (e : Fin 4 ≃ ι) (d : V ℝ) (x : Four.Row ι ℝ) := radial d (edge e x)

structure Rows (e : Fin 4 ≃ ι) (b : Bool) (d : V ℝ) (x : Four.Row ι ℝ) : Prop where
  base : origin (e 0) x (e 0) = 0
  inner : origin (e 0) x (e 1) = depth e d x • d
  outer : origin (e 0) x (e 2) = far e d x • d + arm e d x
  last : origin (e 0) x (e 3) =
    if b then (depth e d x - far e d x) • d + arm e d x
    else far e d x • d - arm e d x

lemma Axis.rows (z : Axis e b d x) : Rows e b d x := by
  refine ⟨sub_self _,z.inner,?_,?_⟩
  · change edge e x = _
    rw [arm,radial,axisPart,far]
    abel
  · change x (e 3)-x (e 0) = _
    have k : x (e 1)-x (e 0) = depth e d x • d := z.inner
    rw [z.last,arm,radial,axisPart,far,k]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> module

lemma arm_cross (k : d ⬝ᵥ d = 1) : arm e d x ⨯₃ arm e d y = area e d x y • d :=
  area_project _ _ _ k

variable [Fintype ι]

lemma Rows.half_position (j : Rows e false d x)
    (with_mass : m (e 2) = m (e 3)) :
    weighted m (origin (e 0) x) =
      (m (e 1) * depth e d x + 2 * m (e 2) * far e d x) • d := by
  rw [weighted,four_sum e,j.base,j.inner,j.outer,j.last,←with_mass]
  simp only [Bool.false_eq_true,ite_false]
  module

lemma Rows.half_spin (i : Rows e false d x) (j : Rows e false d y)
    (with_mass : m (e 2) = m (e 3)) :
    weighted m (fun k=>origin (e 0) x k ⨯₃ origin (e 0) y k) =
      (2 * m (e 2)) • (arm e d x ⨯₃ arm e d y) := by
  rw [weighted,four_sum e,i.base,i.inner,i.outer,i.last,j.base,j.inner,j.outer,j.last,←with_mass]
  simp only [Bool.false_eq_true,ite_false,map_zero,map_add,map_sub,
    map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,cross_self]
  module

lemma Rows.mirror_position (j : Rows e true d x)
    (A : m (e 0) = m (e 1)) (B : m (e 2) = m (e 3)) :
    weighted m (origin (e 0) x) =
      ((m (e 0)+m (e 2)) * depth e d x) • d + (2 * m (e 2)) • arm e d x := by
  rw [weighted,four_sum e,j.base,j.inner,j.outer,j.last,←A,←B]
  simp only [ite_true]
  module

lemma Rows.mirror_spin (i : Rows e true d x) (j : Rows e true d y)
    (B : m (e 2) = m (e 3)) :
    weighted m (fun k=>origin (e 0) x k ⨯₃ origin (e 0) y k) =
      (2*m (e 2)) • (arm e d x ⨯₃ arm e d y) +
        (m (e 2)*depth e d x) • (d ⨯₃ arm e d y) +
        (m (e 2)*depth e d y) • (arm e d x ⨯₃ d) := by
  rw [weighted,four_sum e,i.base,i.inner,i.outer,i.last,j.base,j.inner,j.outer,j.last,←B]
  simp only [ite_true,map_zero,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,cross_self]
  module

end Rotor
