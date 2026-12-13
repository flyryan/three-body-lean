module

public import ThreeBody.NegativeLaunch
public import ThreeBody.LateLaunch
public import Mathlib.Data.Set.Card

/-! # Exactly two direct three-body launches in an explicit negative energy range

The almost parabolic count uses no restrictions on the masses or on the
shape other than positivity and noncollinearity. A stronger late uniqueness
test holds independently of the early-branch cutoff.
-/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman

namespace Sundman.Arc
variable (C : Arc) {t I : ℝ}

lemma late_size (hi : 0 < I) (hs : √I ≤ C.radius π)
    (ht : 5*C.period/9 ≤ t) : 3*I < 2*(-C.e)*t^2 := by
  rw [radius_pi] at hs
  rw [half_period,elapsed_pi] at ht
  have ha := C.axis
  have hl := C.speed
  have h₁ : 3.48*C.a < C.l*t := by
    have he : C.l*(C.a/C.l*π) = C.a*π := by field_simp
    linarith only [ha,he,mul_le_mul_of_nonneg_left ht hl.le,
      mul_lt_mul_of_pos_left pi_gt_d4 ha]
  have h₂ := pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0)
  have h₃ := pow_le_pow_left₀ (sqrt_nonneg _) hs 2
  rw [sq_sqrt hi.le] at h₃
  unfold e
  linarith only [h₂,h₃,sq_nonneg C.a]

end Sundman.Arc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {M : Masses} {Q V W : Bodies E} {z : E} {u v H : ℝ}

/-- Throughout the larger size range, at most one direct launch can take
at least five ninths of a reference period. -/
theorem Collapse.late_unique (A : Collapse M Q z u V) (B : Collapse M Q z v W)
    (hq : triangle Q) (h : 0 < H) (hr : H*√(M.spread Q) ≤ kappa M)
    (he : M.energyOf Q V = -H) (hf : M.energyOf Q W = -H)
    (hu : 5*(Arc.reference M h).period/9 ≤ u) (hv : 5*(Arc.reference M h).period/9 ≤ v) :
    u = v ∧ V = W := by
  let C := Arc.reference M h
  have hs : √(M.spread Q) ≤ C.radius π := by
    rw [Arc.ref_peak,le_div_iff₀ h,mul_comm]
    exact hr
  have ha := Placement.size_pos M (⟨Q,hq⟩ : Placement E)
  have h₁ := C.late_size ha hs hu
  have h₂ := C.late_size ha hs hv
  rw [show C.e = -H from Arc.ref_energy M h] at h₁ h₂
  exact A.only_late B hq he hf (neg_nonpos.mpr h.le) h₁ h₂

/-- The full count in physical variables. Every other direct launch at
this energy is one of the two displayed time and velocity pairs. -/
theorem exactly_two_negative (M : Masses) (hq : triangle Q) (b : E)
    (h : 0 < H) (hr : H*√(M.spread Q) ≤ Arc.ratio*kappa M) :
    let P := (Arc.reference M h).period
    ∃ (s u : ℝ) (V W : Bodies E), 0 < s ∧ s < P/4 ∧ 3*P/4 < u ∧ V ≠ W ∧
      ∀ (t : ℝ) (U : Bodies E),
        (Collapse M Q b t U ∧ M.energyOf Q U = -H) ↔
        (t = s ∧ U = V) ∨ (t = u ∧ U = W) := by
  let P := (Arc.reference M h).period
  have hp : 0 < P := (Arc.reference M h).period_pos
  have hi := hr.trans (mul_le_of_le_one_left (kappa_pos M).le Arc.ratio_range.2.le)
  obtain ⟨⟨⟨s,V⟩,⟨ha,he,hs⟩,huq⟩,⟨u,W,hb,hf,hu⟩,hall⟩ := negative_split M hq b h hr
  change Collapse M Q b s V at ha
  change s < P/4 at hs
  change 3*P/4 < u at hu
  refine ⟨s,u,V,W,ha.due,hs,hu,?_,?_⟩
  · intro hh
    subst W
    linarith only [ha.time_unique hb,hs,hu,hp]
  intro t U
  constructor
  · rintro ⟨hU,hg⟩
    rcases hall t U hU hg with ht|ht
    · exact Or.inl (Prod.mk.inj (huq (t,U) ⟨hU,hg,ht⟩))
    change 3*P/4 < t at ht
    exact Or.inr (hU.late_unique hb hq h hi hg hf
      (by linarith only [hp,ht]) (by linarith only [hp,hu]))
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨ha,he⟩
  exact ⟨hb,hf⟩

/-- A convenient rational test. Count just velocities, with time free. -/
theorem two_velocities (M : Masses) (hq : triangle Q) (b : E)
    (h : 0 < H) (hr : H*√(M.spread Q) ≤ 0.82*kappa M) :
    {V : Bodies E | ∃ t, Collapse M Q b t V ∧ M.energyOf Q V = -H}.ncard = 2 := by
  have hh := hr.trans (mul_le_mul_of_nonneg_right Arc.ratio_range.1.le (kappa_pos M).le)
  obtain ⟨s,u,V,W,_,_,_,hne,hall⟩ := exactly_two_negative M hq b h hh
  have he : {U : Bodies E | ∃ t, Collapse M Q b t U ∧ M.energyOf Q U = -H} = {V,W} := by
    ext U
    simp only [mem_ofPred_eq,hall,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨t,⟨_,h₁⟩|⟨_,h₁⟩⟩
      · exact Or.inl h₁
      exact Or.inr h₁
    rintro (h₁|h₁)
    · exact ⟨s,Or.inl ⟨rfl,h₁⟩⟩
    exact ⟨u,Or.inr ⟨rfl,h₁⟩⟩
  rw [he,ncard_pair hne]

end ThreeBody
