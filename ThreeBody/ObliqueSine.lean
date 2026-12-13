module

public import ThreeBody.ObliqueSector

/-! # Eccentricity and angular impulse relative to the initial sine -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def spinCap (K Tmax : ℝ) := 2*K^3*Tmax

def sineCap (s K Tmax : ℝ) :=
  (spinCap K Tmax * K * (s+K+K) + (2*(2*K^3) +
    (K*K*2*K + spinCap K Tmax*K*K))) * Tmax

namespace Sector
variable (N : Sector P s K Tmax)
include N

lemma reducedH_small (ht : t ∈ Ico 0 P.T) : |reducedH P t| ≤ P.ε^3 * spinCap K Tmax := by
  have h := N.change (y := reducedH P) (B := P.ε^3 * (2*K^3)) ht
    (N.Hc.div_const _) (by
      intro x hx
      refine ⟨_,(N.dH x hx).div_const (P.S 0),?_⟩
      have ha := N.a_bound hx
      have hh := prod_bound (prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le
        (N.torque _ hx)) (prod_bound ha ha)) (N.ratio_bound (Ioo_subset_Ico_self hx))
      rw [sineRatio,← mul_div_assoc,← sq] at hh
      exact hh.trans_eq (by ring))
  rw [show reducedH P 0 = 0 by simp [reducedH,N.zero],sub_zero] at h
  exact h.trans_eq (by unfold spinCap; ring)

lemma reducedH_bound (he : P.ε ≤ 1) (ht : t ∈ Ico 0 P.T) :
    |reducedH P t| ≤ spinCap K Tmax := by
  have := N.bound
  have := N.time.trans_le N.cap
  exact (N.reducedH_small ht).trans (mul_le_of_le_one_left
    (by unfold spinCap; positivity) (pow_le_one₀ N.small.le he))

lemma beta_normal (ht : t ∈ Ioo 0 P.T) (he : P.ε ≤ 1) :
    |β P t / P.S 0| ≤ K*K*2*K + spinCap K Tmax*K*K := by
  have hi := Ioo_subset_Ico_self ht
  have h₁ := prod_bound (prod_bound (prod_bound (N.torque _ ht) (N.a_bound ht))
    (N.ratio_bound hi)) (N.au_bound ht)
  have h₂ := prod_bound (prod_bound (N.reducedH_bound he hi) (N.force _ ht)) (N.a_bound ht)
  have hh := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hp := N.sine0
  convert! hh using 2
  unfold β sineRatio reducedH
  ring

lemma reducedY_small (ht : t ∈ Ico 0 P.T) (he : P.ε ≤ 1) :
    |reducedY P s t - s| ≤ P.ε^3 * sineCap s K Tmax := by
  have hp := N.sine0
  have h := N.change (y := reducedY P s)
    (B := P.ε^3 * (spinCap K Tmax * K * (s+K+K) + (2*(2*K^3) +
      (K*K*2*K + spinCap K Tmax*K*K)))) ht (N.XY_cont.2.div_const _) (by
      intro x hx
      refine ⟨_,(N.Y_deriv hx).div_const (P.S 0),?_⟩
      have hi := Ioo_subset_Ico_self hx
      have ht' := prod_bound (prod_bound (N.reducedH_small hi)
        ((abs_of_nonneg (N.recoil _ hx).1).trans_le (N.recoil _ hx).2)) (N.XY_bound hx).1
      have h₁ := prod_bound (N.ratio_bound hi) (N.forcing hx).1
      have h₂ := unit_left (N.on_circle hi).1 (N.beta_normal hx he)
      have hv := prod_bound (abs_of_pos (pow_pos N.small 3)).le
        ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      have hh := (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le ht') hv)
      convert! hh using 1
      · congr 1
        unfold reducedH sineRatio
        ring
      ring)
  have h₀ : reducedY P s 0 = s := by
    simp only [reducedY,Y,tangent,radial,N.zero,N.rest,N.unit]
    field_simp
    ring
  rw [h₀] at h
  exact h.trans_eq (by unfold sineCap; ring)

end Sector

end ThreeBody.Release.Oblique
