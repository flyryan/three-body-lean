module

public import ThreeBody.SpaceFlyoutWaveIdentity

/-! # A finite residual validator with a uniform bound to infinite time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
/-- None makes no assertion. A successful result is the derivative cost.
The coefficients are unrestricted rational inputs. -/
def verify (C : Config) (P : Series) : Option ℚ :=
  match Rates.build C with
  | none => none
  | some v =>
    let r := P.residual C v
    if (0 < C.order) && P.above 1 && (0 ≤ r.error) && r.cancel then some r.error else none

def tailCost (C : Config) (d : ℚ) := 500*d/(24/100*C.speed.lo*C.order)

variable {C : Config} {P : Series} {d : ℚ}

theorem verify_sound (hp : C.speed.Allows p) (hv : verify C P = some d) :
    Corrector P.val P.rate p d C.order := by
  cases hV : Rates.build C with
  | none => simp [verify,hV] at hv
  | some v =>
    rw [verify,hV] at hv
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    split at hv
    next he =>
      have hd := Option.some.inj hv
      subst d
      obtain ⟨⟨⟨hN,hp₁⟩,hd⟩,hc⟩ := he
      refine ⟨hN,by exact_mod_cast hd,⟨P.weight C.speed,fun h => ?_⟩,?_,?_⟩
      · exact Series.small h hp hp₁
      · intro W s l b h hx
        exact P.derivative h (speed_pos hx)
      · intro x b hx
        exact (P.residual_ok hx hp (Rates.build_ok hx hp hV)).residual hc
    contradiction

lemma cost (hp : C.speed.Allows p) (hN : 0 < C.order) (hd : 0 ≤ (d:ℝ)) :
    budget C.order p d ≤ (tailCost C d:ℝ) := by
  have hl : 0 < (C.speed.lo:ℝ) := by exact_mod_cast hp.1
  rw [budget,tailCost]
  push_cast
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact hp.2.1

/-- A successful check controls the true tuned angular momentum at this
speed. The computed trajectory and the polynomial proposal are independent. -/
theorem launch_bound {k : ℝ} (hp : C.speed.Allows p) (hv : verify C P = some d)
    (h : Slow.selects p k) :
    |k+(frequency k)⁻¹*(P.val (origin p k)).re| ≤ (tailCost C d:ℝ) := by
  have hc := verify_sound hp hv
  exact (hc.launch h).trans (cost hp hc.order hc.nonneg)

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
