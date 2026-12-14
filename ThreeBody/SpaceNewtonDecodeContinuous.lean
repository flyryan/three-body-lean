module

public import ThreeBody.SpaceNewtonDecodeFlow

/-! # Continuity of the physical distance minimum and its unique time in each window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

variable {P₀ : ℝ → ℝ → Triple3} {f₁ : ℝ → ℝ} {p₁ : Pair} {l r : ℝ}

lemma least (hh : Pass F l r p₁ t) (hc : y ∈ Icc l r) :
    distance F p₁ t ≤ distance F p₁ y := by
  rcases eq_or_ne y t with rfl | h
  · rfl
  exact (hh.strict hc h).le

variable (hc : ContinuousOn (fun y => stateOf (P₀ y) 0) (Icc (-1:ℝ) 1))
    (ha : ∀ y ∈ Icc (-1:ℝ) 1, Clear M (P₀ y) d z)
    (hl : 0 ≤ l) (hr : r ≤ z)
    (hp : ∀ y ∈ Icc (-1:ℝ) 1, Pass (P₀ y) l r p₁ (f₁ y))

include hc ha hl hr hp

theorem minimum_continuous :
    ContinuousOn (fun y => distance (P₀ y) p₁ (f₁ y)) (Icc (-1:ℝ) 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := uniform_in_time hc ha hx hε
  refine ⟨δ,hδ,fun y hy hey => ?_⟩
  have hv := hu y hy hey p₁
  have hm := hp x hx
  have hn := hp y hy
  have h₁ := Ioo_subset_Icc_self hm.here
  have h₂ := Ioo_subset_Icc_self hn.here
  have h₃ := Icc_subset_Icc hl hr
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [least hm h₂,(abs_lt.mp (hv _ (h₃ h₂))).1]
  linarith only [least hn h₁,(abs_lt.mp (hv _ (h₃ h₁))).2]

theorem time_continuous : ContinuousOn f₁ (Icc (-1:ℝ) 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let S := Icc l r \ Metric.ball (f₁ x) ε
  by_cases hS : S.Nonempty
  · have hm := hp x hx
    have hK : IsCompact S := isCompact_Icc.diff Metric.isOpen_ball
    obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hS
      ((hm.cont p₁).mono (show S ⊆ Icc l r from Set.sdiff_subset))
    have he : u ≠ f₁ x := by
      intro h
      apply hu.2
      rw [h]
      exact Metric.mem_ball_self hε
    have hs := hm.strict hu.1 he
    obtain ⟨δ,hδ,hv⟩ := uniform_in_time hc ha hx (div_pos (sub_pos.mpr hs) (by norm_num : (0:ℝ)<2))
    refine ⟨δ,hδ,fun y hy hey => ?_⟩
    by_contra hh
    have hn := hp y hy
    have h₁ := Ioo_subset_Icc_self hm.here
    have h₂ := Ioo_subset_Icc_self hn.here
    have h₃ := Icc_subset_Icc hl hr
    have h₄ := hmin (show f₁ y ∈ S from ⟨h₂,hh⟩)
    have hm' := hv y hy hey p₁
    change distance (P₀ x) p₁ u ≤ distance (P₀ x) p₁ (f₁ y) at h₄
    linarith only [h₄,least hn h₁,(abs_lt.mp (hm' _ (h₃ h₁))).2,
      (abs_lt.mp (hm' _ (h₃ h₂))).1]
  refine ⟨1,one_pos,fun y hy _ => ?_⟩
  by_contra hh
  exact hS ⟨f₁ y,Ioo_subset_Icc_self (hp y hy).here,hh⟩

end Ribbon.Recover

end Newton

end ThreeBody.Space
