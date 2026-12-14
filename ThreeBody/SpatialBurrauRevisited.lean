module

public import ThreeBody.SpatialBurrauWindows

/-! # Exactly which relative positions are revisited arbitrarily late -/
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

variable {A L : E}

/-- A target the relative displacement revisits to arbitrary
accuracy at arbitrarily late times. -/
def revisited (f : ℝ → Triple3) : Set E :=
  {L | ∀ e : ℝ, 0 < e → ∀ a : ℝ, ∃ t ≥ a, ‖L-pair (f t)‖ < e}

lemma closed_locus (A B : E) : IsClosed (locus A B) := by
  have h₁ : Continuous (fun x : E => ⟪A,x⟫) := continuous_const.inner continuous_id
  have h₂ : Continuous (fun x : E => ‖x‖+⟪B,x⟫) :=
    continuous_norm.add (continuous_const.inner continuous_id)
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)

theorem Follows.exactly (h : Follows f T A B) :
    revisited f = locus A B := by
  ext L
  constructor
  · intro hl
    by_contra hn
    obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp (closed_locus A B).isOpen_compl L
      (show L ∈ (locus A B)ᶜ from hn)
    obtain ⟨a,ha⟩ := eventually_atTop.1 (h.converges (by linarith : 0 < e/2))
    obtain ⟨t,ht,hz⟩ := hl (e/2) (by linarith : 0 < e/2) a
    obtain ⟨x,hx,hw⟩ := (ha t ht).1 t ⟨le_rfl,by linarith⟩
    have hd : x ∈ Metric.ball L e := by
      rw [Metric.mem_ball]
      apply lt_of_le_of_lt (dist_triangle x (pair (f t)) L)
      rw [dist_comm _ L,dist_eq_norm,dist_eq_norm]
      linarith only [hw,hz]
    exact hball hd hx
  intro hl e he a
  obtain ⟨s,hs,ha⟩ := ((h.converges (by linarith : 0 < e/2)).and (eventually_ge_atTop a)).exists
  obtain ⟨t,ht,hw⟩ := hs.2 L hl
  exact ⟨t,ha.trans ht.1,hw.trans_lt (half_lt_self he)⟩

end Burrau

end ThreeBody.Space
