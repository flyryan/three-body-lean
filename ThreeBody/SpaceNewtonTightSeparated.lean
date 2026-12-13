module

public import ThreeBody.SpaceNewtonTightNearby

/-! # Three distance bounds give a sharper response than one minimum gap. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

structure Separated (P : Triple3) (a b c : ℝ) : Prop where
  ab : a ≤ ‖P.2.1-P.1‖
  bc : b ≤ ‖P.2.2-P.2.1‖
  ac : c ≤ ‖P.2.2-P.1‖

lemma Separated.relax (h : Separated P (a+2*ρ) (b+2*ρ) (c+2*ρ)) (hp : 0 ≤ ρ) :
    Separated P a b c :=
  ⟨(le_add_of_nonneg_right (by positivity)).trans h.ab,
   (le_add_of_nonneg_right (by positivity)).trans h.bc,
   (le_add_of_nonneg_right (by positivity)).trans h.ac⟩

lemma Separated.transfer (h : Separated P (a+2*ρ) (b+2*ρ) (c+2*ρ))
    (hq : ‖Q-P‖ ≤ ρ) : Separated Q a b c := by
  have ha {d : ℝ} {u v : E} (hv : d+2*ρ ≤ ‖v‖) (hc : ‖u-v‖ ≤ 2*ρ) : d ≤ ‖u‖ := by
    have hn := norm_le_norm_sub_add v u
    rw [norm_sub_rev v] at hn
    linarith only [hv,hc,hn]
  obtain ⟨x,y,z⟩ := split_bound (gaps_close hq)
  exact ⟨ha h.ab x,ha h.bc y,ha h.ac z⟩

def growth (M : Masses) (a b c : ℝ) :=
  max (4 * (M.G * M.m₂ / a^3 + M.G * M.m₃ / c^3))
    (max (4 * (M.G * M.m₃ / b^3 + M.G * M.m₁ / a^3))
      (4 * (M.G * M.m₁ / c^3 + M.G * M.m₂ / b^3)))

lemma gravity_rows (M : Masses) (hr : 0 ≤ ρ)
    (h₁ : ‖P.1‖ ≤ 2*(2*ρ)/a^3) (h₂ : ‖P.2.1‖ ≤ 2*(2*ρ)/b^3)
    (h₃ : ‖P.2.2‖ ≤ 2*(2*ρ)/c^3) :
    ‖gravity M P‖ ≤ growth M a b c * ρ := by
  have h {α β d e : ℝ} {u v w : E} (hα : 0 < α) (hβ : 0 < β)
      (hu : ‖u‖ ≤ 2*(2*ρ)/d^3) (hv : ‖v‖ ≤ 2*(2*ρ)/e^3)
      (hw : ‖w‖ ≤ ‖α • u‖ + ‖β • v‖)
      (hc : 4 * (M.G*α/d^3+M.G*β/e^3) ≤ growth M a b c) :
      ‖M.G • w‖ ≤ growth M a b c * ρ := by
    rw [norm_smul,Real.norm_of_nonneg M.grav.le]
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hα.le,Real.norm_of_nonneg hβ.le] at hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hr)
    have hxy := hw.trans (add_le_add (mul_le_mul_of_nonneg_left hu hα.le)
      (mul_le_mul_of_nonneg_left hv hβ.le))
    exact (mul_le_mul_of_nonneg_left hxy M.grav.le).trans_eq (by ring)
  apply join_bound
  · exact h M.h₂ M.h₃ h₁ h₃ (norm_add_le _ _) (le_max_left _ _)
  · exact h M.h₃ M.h₁ h₂ h₁ (norm_sub_le _ _) (le_max_of_le_right (le_max_left _ _))
  apply h M.h₁ M.h₂ h₃ h₂ _ (le_max_of_le_right (le_max_right _ _))
  exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])

theorem accel_response (M : Masses) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : Separated P a b c) (hq : Separated Q a b c) :
    ‖M.accel P - M.accel Q‖ ≤ growth M a b c * ‖P-Q‖ := by
  change ‖gravity M (pulls P) - gravity M (pulls Q)‖ ≤ _
  rw [gravity_sub]
  have h {u v : E} {d : ℝ} (hd : 0 < d) (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖)
      (he : ‖u-v‖ ≤ 2*‖P-Q‖) :
      ‖pull u - pull v‖ ≤ 2*(2*‖P-Q‖)/d^3 :=
    (pull_lip hd hu hv).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity))
  obtain ⟨x,y,z⟩ := split_bound (gaps_close (P := P) (Q := Q) le_rfl)
  exact gravity_rows M (a := a) (b := b) (c := c) (norm_nonneg _) (h ha hp.ab hq.ab x)
    (h hb hp.bc hq.bc y) (h hc hp.ac hq.ac z)

end Tight

end Newton

end ThreeBody.Space
