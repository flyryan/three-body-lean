module

public import ThreeBody.SpatialBurrauRest
public import ThreeBody.SpaceNewtonBurrauFinish

/-! # Joining the certified interval to the permanent escape proof -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {gs : List Newton.Panel}

lemma to_departure (h : Newton.Burrau.Exit P Z) : Departing P Z :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

lemma at_rest : Seven.velocities 0 = 0 := by
  ext i <;> fin_cases i <;> norm_num [Seven.velocities,Seven.vector]

/-- A quantitative version for a whole flight, separating the finite
interval of verified motion from the subsequent estimates. -/
structure Ejection (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  prefixBound : ∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Newton.Apart (f t) (1/2500)
  tailBound : Escape f D 72

theorem attach (H : MaximalFlight masses Q V D f) (he : masses.energyOf Q V ≤ -12)
    (ha : ∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Newton.Apart (f t) (1/2500))
    (hx : Newton.Burrau.Exit (f 72) (deriv f 72)) : Ejection D f := by
  obtain ⟨ht,hh⟩ := ha 72 (by norm_num)
  have h : Launch f D 72 :=
    ⟨⟨_,he,H.flight⟩,ht,hh.ordinary (by norm_num),to_departure hx⟩
  exact ⟨ha,h.escape H⟩

lemma Ejection.all (h : Ejection D f) (ht : 0 ≤ t) :
    t ∈ D ∧ Newton.Apart (f t) (1/2500) := by
  rcases le_total t 72 with hs|hs
  · obtain ⟨hd,ha,hb,hc⟩ := h.prefixBound t ⟨ht,hs⟩
    exact ⟨hd,ha,hb,hc⟩
  obtain ⟨ha,hb,hc⟩ := h.tailBound.separation t hs
  exact ⟨h.tailBound.domain hs,by linarith,by linarith,by linarith⟩

/-- The initial velocities are literally zero and all starting
coordinates are exact. One test over a finite list suffices. -/
theorem from_rest (H : MaximalFlight masses initial 0 D f)
    (ha : Newton.Burrau.test gs = true) : Ejection D f := by
  have H' : MaximalFlight masses initial (Seven.velocities 0) D f := by
    rwa [at_rest]
  obtain ⟨h,hx⟩ := Newton.Burrau.certified H' ha
  exact attach H (by rw [energy]; norm_num) h hx

theorem Ejection.both (H : MaximalFlight masses Q 0 D f) (hq : Sundman.ordinary Q)
    (h : Ejection D f) (t : ℝ) :
    t ∈ D ∧ Newton.Apart (f t) (1/2500) ∧ f t = f |t| := by
  obtain ⟨ht,hh⟩ := h.all (abs_nonneg t)
  rcases le_total 0 t with hs|hs
  · rw [abs_of_nonneg hs] at ht hh ⊢
    exact ⟨ht,hh,rfl⟩
  obtain ⟨hd,he⟩ := rest_reflect hq H ht
  rw [abs_of_nonpos hs,neg_neg] at hd he
  rw [abs_of_nonpos hs] at hh ⊢
  exact ⟨hd,by rwa [he],he⟩

end Burrau

end ThreeBody.Space
