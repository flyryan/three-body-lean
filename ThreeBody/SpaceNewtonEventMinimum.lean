module

public import ThreeBody.SpaceNewtonEventPair

/-! # A strictly rising radial product detects one actual local minimum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

def radialPair (U V : ℝ → E) (x : ℝ) := ⟪U x,V x⟫
def slopePair (U V A : ℝ → E) (x : ℝ) := ⟪U x,A x⟫ + ⟪V x,V x⟫

structure PairLaw (U V A : ℝ → E) : Prop where
  vel : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt U (V x) x
  acc : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt V (A x) x

variable (C : PairLaw U V₀ A₀)
include C

lemma PairLaw.zero (hx : x ∈ Icc (0:ℝ) 1) (hm : IsLocalMin (fun x => ‖U x‖) x) :
    radialPair U V₀ x = 0 := by
  have he : IsLocalMin (fun z => ‖U z‖^2) x := by
    change ∀ᶠ z in 𝓝 x, ‖U x‖^2 ≤ ‖U z‖^2
    change ∀ᶠ z in 𝓝 x, ‖U x‖ ≤ ‖U z‖ at hm
    exact hm.mono fun z h => pow_le_pow_left₀ (norm_nonneg _) h 2
  have hz := he.hasDerivAt_eq_zero (C.vel x hx).norm_sq
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

lemma PairLaw.rate (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (radialPair U V₀) (slopePair U V₀ A₀ x) x :=
  (C.vel x hx).inner ℝ (C.acc x hx)

lemma PairLaw.cont : ContinuousOn (radialPair U V₀) (Icc (0:ℝ) 1) :=
  fun _ hx => (C.rate hx).continuousAt.continuousWithinAt

theorem PairLaw.rising (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < slopePair U V₀ A₀ x) :
    StrictMonoOn (radialPair U V₀) (Icc (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) C.cont ?_
  intro x hx
  have hh := interior_subset hx
  rw [(C.rate hh).deriv]
  exact hp x hh

lemma PairLaw.change (ha : 0 ≤ a₀) (hab : a₀ < a₁) (hb : a₁ ≤ 1) :
    ∃ u ∈ Ioo a₀ a₁,
      ‖U a₁‖^2 - ‖U a₀‖^2 = 2 * radialPair U V₀ u * (a₁-a₀) := by
  have hc : Icc a₀ a₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hd (x : ℝ) (hx : x ∈ Icc a₀ a₁) :
      HasDerivAt (fun y => ‖U y‖^2) (2*radialPair U V₀ x) x := (C.vel x (hc hx)).norm_sq
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun y => ‖U y‖^2)
    (fun x => 2*radialPair U V₀ x) hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨u,hu,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

lemma PairLaw.smallest (hs : StrictMonoOn (radialPair U V₀) (Icc (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hz : radialPair U V₀ x = 0) :
    IsLocalMin (fun y => ‖U y‖) x := by
  change ∀ᶠ y in 𝓝 x, ‖U x‖ ≤ ‖U y‖
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz',he⟩ := C.change hx.1.le h hy.2.le
    have hp := hs (Ioo_subset_Icc_self hx) ⟨(hx.1.trans hz'.1).le,(hz'.2.trans hy.2).le⟩ hz'.1
    rw [hz] at hp
    apply sub_nonneg.mp
    rw [he]
    exact (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr h)).le
  · exact le_rfl
  obtain ⟨z,hz',he⟩ := C.change hy.1.le h hx.2.le
  have hp := hs ⟨(hy.1.trans hz'.1).le,(hz'.2.trans hx.2).le⟩ (Ioo_subset_Icc_self hx) hz'.2
  rw [hz] at hp
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (show (0:ℝ)<2 by norm_num) hp)
    (sub_pos.mpr h)
  exact sub_nonpos.mp (he.le.trans hn.le)

end Newton

end ThreeBody.Space
