module

public import ThreeBody.SpaceNewtonRibbonMonitor

/-! # A uniform prediction error from the midpoint residual and a slope floor -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

variable {U₀ V₀ A₀ : ℝ → E} {m₀ d₀ e₀ τ : ℝ}
variable (H : PairLaw U₀ V₀ A₀)
include H

lemma ramp (hm : ∀ t ∈ Icc (0:ℝ) 1, m₀ ≤ slopePair U₀ V₀ A₀ t)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    m₀*(y-x) ≤ radialPair U₀ V₀ y - radialPair U₀ V₀ x := by
  have ht : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx hy
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (radialPair U₀ V₀)
    (slopePair U₀ V₀ A₀) hxy (H.cont.mono ht) (fun _ h => H.rate (ht (Ioo_subset_Icc_self h)))
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp he]
  exact mul_le_mul_of_nonneg_right (hm _ (ht (Ioo_subset_Icc_self hu))) (sub_nonneg.mpr hxy.le)

lemma zero_near (hm : ∀ t ∈ Icc (0:ℝ) 1, m₀ ≤ slopePair U₀ V₀ A₀ t)
    (hd : 0 < d₀) (hu : d₀ < 1/2)
    (hb : |radialPair U₀ V₀ (1/2)| ≤ e₀) (he : e₀ < m₀*d₀) :
    ∃ t ∈ Ioo (0:ℝ) 1, radialPair U₀ V₀ t = 0 ∧ |t-1/2| < d₀ := by
  let a := 1/2-d₀
  let b := 1/2+d₀
  have ha : 0 < a := sub_pos.mpr hu
  have hz : b < 1 := by unfold b; linarith
  have hl : a < 1/2 := sub_lt_self _ hd
  have hr : 1/2 < b := lt_add_of_pos_right _ hd
  have h₁ := ramp H hm ha.le hl (by norm_num)
  have h₂ := ramp H hm (by norm_num) hr hz.le
  have hn : radialPair U₀ V₀ a < 0 := by
    rw [show 1/2-a = d₀ by unfold a; ring] at h₁
    linarith only [h₁,he,(abs_le.mp hb).2]
  have hp : 0 < radialPair U₀ V₀ b := by
    rw [show b-1/2 = d₀ by unfold b; ring] at h₂
    linarith only [h₂,he,(abs_le.mp hb).1]
  obtain ⟨z,hz',h₀⟩ := intermediate_value_Icc (hl.trans hr).le
    (H.cont.mono (Icc_subset_Icc ha.le hz.le)) ⟨hn.le,hp.le⟩
  have hza := hz'.1.lt_of_ne (fun eq => hn.ne (congrArg (radialPair U₀ V₀) eq |>.trans h₀))
  have hzb := hz'.2.lt_of_ne (fun eq => hp.ne (h₀.symm.trans (congrArg (radialPair U₀ V₀) eq)))
  refine ⟨z,⟨ha.trans hza,hzb.trans hz⟩,h₀,?_⟩
  unfold a at hza
  unfold b at hzb
  rw [abs_lt]; constructor <;> linarith

lemma distance_square_shift (hu : StrictMonoOn (radialPair U₀ V₀) (Icc (0:ℝ) 1))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : radialPair U₀ V₀ t = 0)
    (hb : |radialPair U₀ V₀ (1/2)| ≤ e₀) (hh : |t-1/2| ≤ d₀) :
    |‖U₀ t‖^2 - ‖U₀ (1/2)‖^2| ≤ 2*e₀*d₀ := by
  have he : 0 ≤ e₀ := (abs_nonneg _).trans hb
  have hd : 0 ≤ d₀ := (abs_nonneg _).trans hh
  have hc : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  rcases lt_trichotomy t (1/2) with h|h|h
  · obtain ⟨z,hz',h₁⟩ := H.change ht.1 h hc.2
    have hj : z ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hz'.1.le,hz'.2.le.trans hc.2⟩
    have hp := hu ht hj hz'.1
    rw [hz] at hp
    have hh' := hu hj hc hz'.2
    rw [abs_sub_comm, h₁, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sub_pos.mpr h),
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh'.le.trans (abs_le.mp hb).2) (by norm_num))
      (by linarith only [(abs_le.mp hh).1]) (by linarith) (by positivity)
  · rw [h,sub_self,abs_zero]; positivity
  · obtain ⟨z,hz',h₁⟩ := H.change hc.1 h ht.2
    have hj : z ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans hz'.1.le,hz'.2.le.trans ht.2⟩
    have hp := hu hj ht hz'.2
    rw [hz] at hp
    have hh' := hu hc hj hz'.1
    rw [h₁,abs_mul,abs_mul,abs_of_neg hp,abs_of_pos (sub_pos.mpr h),
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hh',(abs_le.mp hb).1]) (by norm_num))
      (abs_le.mp hh).2 (by linarith) (by positivity)

lemma distance_shift (hu : StrictMonoOn (radialPair U₀ V₀) (Icc (0:ℝ) 1))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : radialPair U₀ V₀ t = 0)
    (hb : |radialPair U₀ V₀ (1/2)| ≤ e₀) (hh : |t-1/2| ≤ d₀)
    (hp : 0 < τ) (hf : τ ≤ ‖U₀ (1/2)‖) :
    |‖U₀ t‖ - ‖U₀ (1/2)‖| ≤ 2*e₀*d₀/τ :=
  distance_error hp hf (distance_square_shift H hu ht hz hb hh)

end Ribbon

end Newton

end ThreeBody.Space
