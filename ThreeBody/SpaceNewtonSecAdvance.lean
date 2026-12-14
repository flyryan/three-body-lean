module

public import ThreeBody.SpaceNewtonSecPath

/-! # Propagation of the coupled estimate through a change of time coordinates. -/
@[expose] public section
noncomputable section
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

lemma velocity_transfer {l k : ℝ} (hl : 0 < l) (hu : l ≤ x) (hv : |x-y| ≤ l * α)
    (ht : 0 ≤ α)
    (hp : ‖A‖ ≤ d) (hq : ‖B‖ ≤ d)
    (h : ‖x • A - y • B‖ ≤ l*((k-1)*d)*α) : Bound α d (k*d) A B := by
  refine ⟨hp,hq,?_⟩
  apply le_of_mul_le_mul_left _ hl
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg (hl.trans_le hu).le,←norm_smul,show x • (A-B) =
      (x • A - y • B) - (x-y) • B by rw [smul_sub,sub_smul]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add h (mul_le_mul hv hq (norm_nonneg _) (mul_nonneg hl.le ht))).trans_eq (by ring)

lemma scaled_right (hr : 0 < R) (hh : 0 < timeValue R g.span x)
    (b : Anchor) (F : ℝ → Triple3) (r : Bill) :
    rate R b g x F 1 = timeValue R g.span x • drift R (b.after g r.dq r.dv) F x := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  have hu : 0 < ev g.span x := (div_pos_iff_of_pos_right hs).mp hh
  rw [rate,velocityError,mul_one,drift,time_advance,smul_sub,Sheet.speed,atTime,net_right]
  congr 1
  rw [Anchor.rate,Anchor.after,timeValue,smul_smul]
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hu.ne',one_mul]

include hg hc hl hn HF HG hx hy hb
theorem advance (hd : x ≠ y) :
    Together C.size (m+1) (b₁.after g r₁.dq r₁.dv) x y F G := by
  constructor
  · have hh := q_bound hg hc hl hn HF HG hx hy hb hd (right_mem_Icc.mpr zero_le_one)
    simp only [off,positionError,mul_one,Sheet.run,atTime,net_right] at hh
    simp only [offset,time_advance]
    exact hh
  have hv := (along hg hc hl hn HF HG hx hy hb hd (right_mem_Icc.mpr zero_le_one)).2
  rw [scaled_right hg.fence.size (hg.fence.span_pos hx) _ _ r₁,
      scaled_right hg.fence.size (hg.fence.span_pos hy) _ _ r₁] at hv
  exact velocity_transfer hg.fence.positive (hg.fence.clock hx).1
    (delta_h hg.fence hc.smooth hx hy).rise (abs_nonneg _)
    (hg.next hl hn HF hx hb.head).rate (hg.next hl hn HG hy hb.tail).rate hv

end Ribbon.Sec

end Newton

end ThreeBody.Space
