module

public import ThreeBody.SpaceNewtonEventExclude

/-! # Enclose a true minimum distance throughout a short rational time bracket. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {dl dh : ℚ}

def gapError (b : Track) (lo hi : ℚ) :=
  b.dq + capacity b.scale b.v * (hi-lo)

def insideDistance (b : Track) (lo hi dl dh : ℚ) : Bool :=
  let err := gapError b lo hi
  let sq := probeZ b (squareZ b.q) lo
  decide (0 < dl ∧ dh < 3/5 ∧ err < dh ∧ (dl+err)^2 < sq ∧ sq < (dh-err)^2)

variable (hC : Tracking b U V₀ A₀)

include hC in
lemma Tracking.gap_error (hl : 0 < (lo:ℝ)) (hu : (hi:ℝ) < 1)
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) :
    |‖U x‖-‖fitted b.scale b.q lo‖| ≤ (gapError b lo hi:ℝ) := by
  have hc : x ∈ Icc (0:ℝ) 1 := ⟨(hl.trans hx.1).le,(hx.2.trans hu).le⟩
  have hL : (lo:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hl.le,hx.1.le.trans hc.2⟩
  have hV := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hC.first u).hasDerivWithinAt)
    (fun _ ha => capacity_ok b.scale b.v ha) hL hc
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.1.le)] at hV
  unfold gapError
  push_cast
  have hnn := (norm_nonneg _).trans (capacity_ok b.scale b.v hc)
  exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hC.pos x hc) (hV.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub hx.2.le le_rfl) hnn))))

include hC in
lemma Tracking.range (hl : 0 < (lo:ℝ)) (hu : (hi:ℝ) < 1)
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) (he : insideDistance b lo hi dl dh = true) :
    ‖U x‖ ∈ Ioo (dl:ℝ) (dh:ℝ) ∧ ‖U x‖ < 3/5 := by
  simp only [insideDistance,decide_eq_true_eq] at he
  obtain ⟨hd,hb,he,h₁,h₂⟩ := he
  have ha := hC.gap_error hl hu hx
  have hp := (le_abs_self _).trans ha
  have hn := (neg_le_abs _).trans ha
  have h₁' := (Rat.cast_lt (K := ℝ)).mpr h₁
  have h₂' := (Rat.cast_lt (K := ℝ)).mpr h₂
  have hd' := (Rat.cast_lt (K := ℝ)).mpr hd
  have hb' := (Rat.cast_lt (K := ℝ)).mpr hb
  have he' := (Rat.cast_lt (K := ℝ)).mpr he
  push_cast at h₁' h₂' hd' hb'
  rw [probeZ_ok, squareZ, fitted_inner, real_inner_self_eq_norm_sq] at h₁' h₂'
  have hs := (sq_lt_sq₀ (hd'.le.trans (le_add_of_nonneg_right
    ((abs_nonneg _).trans ha))) (norm_nonneg _)).mp h₁'
  have ht := (sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr he'.le)).mp h₂'
  have hw : ‖U x‖ < (dh:ℝ) := by linarith only [hp,ht]
  exact ⟨⟨by linarith only [hn,hs],hw⟩,hw.trans hb'⟩

end Newton

end ThreeBody.Space
