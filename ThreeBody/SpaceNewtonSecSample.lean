module

public import ThreeBody.SpaceNewtonSecAdvance

/-! # Parameter variation of a distance polynomial near the marked midpoint. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

/-- Exact absolute row-sum of the differentiated fitted error at the midpoint. -/
def sampleRate (R : ℕ) (f : Table) (z : Coeff) : ℚ :=
  (freq (minus (middle f) (times (denom f) z)):ℚ)/((denom f:ℚ)*R)

lemma sample_sec (f : Table) (z : Coeff) (hr : 0 < R)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bound |x-y| (sample R f z) (sampleRate R f z)
      (atScale R f x (1/2)-timeValue R z x) (atScale R f y (1/2)-timeValue R z y) := by
  refine scal (sample_ok f z R hx) (sample_ok f z R hy) ?_
  have hd : 0 < ((denom f):ℝ) := by rw [denom_eq]; positivity
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  have he := sec_ev (minus (middle f) (times (denom f) z)) hx hy
  rw [minus_ev,minus_ev,times_ev,times_ev,Int.cast_natCast,val_middle,val_middle,
    ←mul_sub,←mul_sub,←mul_sub,abs_mul,abs_of_pos hd] at he
  rw [atScale,atScale,timeValue,timeValue,←sub_div,←sub_div,←sub_div,abs_div,abs_of_pos hs,
    sampleRate]
  push_cast
  rw [div_mul_eq_mul_div,←div_div,div_le_div_iff_of_pos_right hs,le_div_iff₀ hd,mul_comm]
  exact he

lemma mean_bound {k : ℝ} {f f' : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖f' s‖ ≤ k) :
    |f t - f (1/2)| ≤ k*|t-1/2| :=
  (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb midpoint ht

lemma moving (f : Table) (z : Coeff) (hr : 0 < R)
    (hf : Narrow R (diff f) 16) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hρ : |t-1/2| ≤ ρ) :
    Bound |x-y| ((sample R f z:ℝ)+16*ρ) ((sampleRate R f z:ℝ)+ρ)
      (atScale R f x t-timeValue R z x) (atScale R f y t-timeValue R z y) := by
  have ha := sample_sec f z hr hx hy
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Bound |x-y| 16 1 (atScale R (diff f) x s) (atScale R (diff f) y s) := by
    simpa only [Nat.cast_ofNat] using narrow hr hf hx hy (in_unit hs)
  have hh := mean_bound (f:=fun s => atScale R f x s - atScale R f y s)
    (f':=fun s => atScale R (diff f) x s - atScale R (diff f) y s)
    ht (fun s => (atScale_deriv R f x s).sub (atScale_deriv R f y s))
    (fun s hs => (hl s hs).rise)
  rw [one_mul,mul_comm |x-y|,sub_sub_sub_comm] at hh
  have ha' : Bound |x-y| (16*ρ) ρ
      (atScale R f x t-atScale R f x (1/2)) (atScale R f y t-atScale R f y (1/2)) := by
    refine scal ?_ ?_ (hh.trans (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)))
    · exact (mean_bound ht (atScale_deriv R f x) (fun s hs => (hl s hs).left)).trans
        (mul_le_mul_of_nonneg_left hρ (by norm_num))
    exact (mean_bound ht (atScale_deriv R f y) (fun s hs => (hl s hs).right)).trans
      (mul_le_mul_of_nonneg_left hρ (by norm_num))
  exact (ha.add ha').eqs (by abel) (by abel)

end Ribbon.Sec

end Newton

end ThreeBody.Space
