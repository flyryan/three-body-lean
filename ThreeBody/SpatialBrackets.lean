module

public import ThreeBody.SpatialBracket

/-! # Existence of robust short intervals at every attainable time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

variable {l r : ℚ} {a₀ : ℕ → Sphere} {m bits : ℕ} {angles : ℕ → ℝ}

lemma tiny_interval (hu : |u| < 1/2) (hd : 0 < d) :
    ∃ l r : ℚ, (l:ℝ) < u ∧ u < (r:ℝ) ∧ edgeBound l r ≤ 1/2 ∧ 12*((r:ℝ)-l) < d := by
  obtain ⟨l,hl,hlu⟩ := exists_rat_btwn (show max (-(1/2:ℝ)) (u-d/24) < u
    from max_lt (abs_lt.mp hu).1 (by linarith))
  obtain ⟨r,hur,hr⟩ := exists_rat_btwn (show u < min (1/2) (u+d/24)
    from lt_min (abs_lt.mp hu).2 (by linarith))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr
  refine ⟨l,r,hlu,hur,?_,by linarith⟩
  apply max_le
  · exact abs_le.mpr ⟨h₁.le,hlu.le.trans (abs_lt.mp hu).2.le⟩
  exact abs_le.mpr ⟨(abs_lt.mp hu).1.le.trans hur.le,h₃.le⟩

lemma robust (D : DiskData v a₀) (hu : |u| < 1/2) (ht : stamp (v u) = T)
    (hε : 0 < ε) :
    ∃ l r : ℚ, (l:ℝ) < u ∧ u < (r:ℝ) ∧ edgeBound l r ≤ 1/2 ∧
      ∀ᶠ bits : ℕ in atTop, ∀ A B : Sphere, ‖v l-A‖ ≤ (1/2:ℝ)^bits →
        ‖v r-B‖ ≤ (1/2:ℝ)^bits → Bracket T ε ((1/2:ℝ)^bits) l r A B := by
  have hu' : |u| < 1 := hu.trans (by norm_num)
  have hh := D.positive u hu'
  obtain ⟨l,r,hl,hr,hi,hv⟩ := tiny_interval hu (requiredRadius_pos hh hε)
  have hli := (edge_left _ _).trans_lt (hi.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  have hri := (edge_right _ _).trans_lt (hi.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  have hs : timeResidual T (v l) < 0 :=
    (residual_neg (D.positive _ hli)).mpr
      ((D.clock (abs_lt.mp hli) (abs_lt.mp hu') hl).trans_eq ht)
  have hg : 0 < timeResidual T (v r) :=
    (residual_pos (D.positive _ hri)).mpr
      (ht.symm.trans_lt (D.clock (abs_lt.mp hu') (abs_lt.mp hri) hr))
  have he : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he' := he.const_mul (2*(1+|T|))
  rw [mul_zero] at he'
  have hd := he.add_const (12*((r:ℝ)-l))
  rw [zero_add] at hd
  refine ⟨l,r,hl,hr,hi,?_⟩
  filter_upwards [he'.eventually_lt_const (neg_pos.mpr hs),
    he'.eventually_lt_const hg,hd.eventually_lt_const hv] with n h₁ h₂ h₃
  intro A B hA hB
  have hb := (sphere_height_sub _ _).trans (spread D hl.le hr.le hi hA)
  obtain ⟨h₄,h₅,h₆⟩ := radius_suffices hε hh h₃ hb
  refine ⟨by exact_mod_cast hl.trans hr,hi,?_,?_,h₄,h₅,h₆⟩
  · linarith only [h₁,(abs_le.mp (residual_bound T hA)).1]
  linarith only [h₂,(abs_le.mp (residual_bound T hB)).2]

end Steps

end ThreeBody.Space
