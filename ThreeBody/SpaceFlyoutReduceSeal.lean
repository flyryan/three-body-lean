module

public import ThreeBody.SpaceFlyoutReduceWitness

/-! # Joining the nine derivative contributions and checking their exact sum -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
/-- Split the residual into separately reducible products. No coefficient
bound, candidate generation algorithm, or precision is built into the rule. -/
def product (C : Config) (P : Series) (v : Rates) (i : Axis) :=
  mul C (Jet.pure (P.diff i)) (v.component i)

def assemble (force : Jet) (P : Series) (q : Axis → Jet) :=
  force + combine q + Jet.pure P.correction

theorem combine_rows {C : Config} {P : Series} {v : Rates} {q : Axis → Jet}
    (h : ∀ i, product C P v i = q i) :
    P.residual C v = assemble v.force P q := by
  rw [assemble,←funext h]
  unfold product
  rw [mul_eq]
  rfl

def Checked (C : Config) (P : Series) (d : ℚ) : Prop :=
  ∀ {p : ℝ}, C.speed.Allows p → Corrector P.val P.rate p d C.order

theorem certify {C : Config} {v : Rates} {P : Series} {r : Jet} {q : Axis → Jet}
    (hv : Ready C v)
    (h : ∀ i, product C P v i = q i)
    (he : assemble v.force P q = r)
    (ho : 0 < C.order) (ha : P.above 1 = true) (hd : 0 ≤ r.error)
    (hc : cancel r = true) : Checked C P r.error := by
  rw [cancel_eq] at hc
  intro p hp
  have hr := (combine_rows h).trans he
  refine ⟨ho,by exact_mod_cast hd,⟨P.weight C.speed,fun h₁ => ?_⟩,?_,?_⟩
  · exact Series.small h₁ hp ha
  · intro W s l b h₁ hx
    exact P.derivative h₁ (speed_pos hx)
  intro x b hx
  have hm := P.residual_ok hx hp (hv hx hp)
  rw [hr] at hm
  exact hm.residual hc

def condense (P : Series) : Series :=
  ⟨P.data.map fun a => ⟨a.order,collect ⟨a.row.data.map Wave.Numerical.term⟩⟩⟩

lemma condense_eq : condense = compress := by
  funext P
  unfold condense
  rw [collect_eq]
  rfl

def Priced (C : Config) (f : Wave.Numerical.Formula) : Prop :=
  ∀ {p k : ℝ}, 1 ≤ p → C.speed.Allows p → |k| ≤ 1/100000 →
    |k + Shift.delta f p k - Slow.target p k| ≤ (f.price:ℝ)

theorem priced {C : Config} {P Q : Series} {d cost₀ : ℚ}
    (h : Checked C P d) (ha : condense P = Q)
    (hd : tailCost C d ≤ cost₀) :
    Priced C ⟨Q,cost₀⟩ := by
  rw [condense_eq] at ha
  subst Q
  intro p k hp0 hp hk
  simp only [Shift.delta,compress_eq]
  have hc := h hp
  apply Shift.extend_bound hp0
    (((Shift.forecast_continuous hp0 P).sub (Shift.target_continuous hp0)).abs) _ hk
  intro y D f g
  exact (Shift.Remainder.launch hc g).trans
    ((cost hp hc.order hc.nonneg).trans (by exact_mod_cast hd))

end Tidal.Shooting.Reduce

end ThreeBody.Space
