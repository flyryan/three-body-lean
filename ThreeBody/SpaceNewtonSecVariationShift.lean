module

public import ThreeBody.SpaceNewtonSecJacobian

/-! # Mixed finite difference of gravity with the same small displacement on both trajectories. -/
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

open Transport

lemma pull_shift (hd : 0 < d) (hu : d+‖w‖ ≤ ‖u‖) (hv : d+‖w‖ ≤ ‖v‖) :
    ‖(pull (u+w)-pull u) - (pull (v+w)-pull v)‖ ≤
      24*‖w‖/d^4*‖u-v‖ := by
  let f := fun y : ℝ => pull (u + y • w) - pull (v + y • w)
  let f₁ := fun y : ℝ => variation (u + y • w) w - variation (v + y • w) w
  have h {a : E} (ha : d+‖w‖ ≤ ‖a‖) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      d ≤ ‖a + q • w‖ := by
    have hn := norm_sub_le (a+q • w) (q • w)
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hq.1] at hn
    linarith [mul_le_of_le_one_left (norm_nonneg w) hq.2]
  have hd₁ {a : E} (ha : d+‖w‖ ≤ ‖a‖) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => pull (a + s • w)) (variation (a+q • w) w) q := by
    have hx : HasDerivAt (fun s : ℝ => a + s • w) w q := by
      simpa only [one_smul] using ((hasDerivAt_id' q).smul_const w).const_add a
    exact deriv_pull hx (hd.trans_le (h ha q hq))
  have hu' (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt f (f₁ q) q :=
    (hd₁ hu q hq).sub (hd₁ hv q hq)
  have hz (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : ‖f₁ q‖ ≤ 24*‖w‖/d^4*‖u-v‖ := by
    simpa only [add_sub_add_right_eq_sub] using variation_lip hd (h hu q hq) (h hv q hq) w
  have hs := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hu' q hq).hasDerivWithinAt) hz
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_sub_sub_comm]
  simpa only [f,one_smul,zero_smul,add_zero,sub_zero,norm_one,mul_one] using hs

lemma row_shift (hd : 1/128 ≤ d) (hu : d+2*ρ ≤ ‖u‖) (hv : d+2*ρ ≤ ‖v‖)
    (hw : ‖w‖ ≤ 2*ρ) (h : ‖u-v‖ ≤ α) :
    ‖(pull (u+w)-pull u) - (pull (v+w)-pull v)‖ ≤
      2*(2*(1536*ρ*α))/d^3 := by
  have hp : 0 < d := by linarith
  have hr : 0 ≤ ρ := by linarith [norm_nonneg w]
  have hi := (norm_nonneg _).trans h
  refine (pull_shift hp ((add_le_add le_rfl hw).trans hu) ((add_le_add le_rfl hw).trans hv)).trans ?_
  refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by norm_num : (0:ℝ) ≤ 24)) (by positivity)) h (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hr hi)]

lemma accel_shift (M : Masses) {a₁ a₂ a₃ : ℝ}
    (ha : 1/128 ≤ a₁) (hb : 1/128 ≤ a₂) (hc : 1/128 ≤ a₃)
    (hp : Tight.Separated P (a₁+2*ρ) (a₂+2*ρ) (a₃+2*ρ))
    (hq : Tight.Separated Q (a₁+2*ρ) (a₂+2*ρ) (a₃+2*ρ))
    (hw : ‖V‖ ≤ ρ) (h : ‖P-Q‖ ≤ (1/2)*α) :
    ‖(M.accel (P+V)-M.accel P) - (M.accel (Q+V)-M.accel Q)‖ ≤
      Tight.growth M a₁ a₂ a₃ * (1536*ρ*α) := by
  change ‖(gravity M (pulls (P+V)) - gravity M (pulls P)) -
    (gravity M (pulls (Q+V))-gravity M (pulls Q))‖ ≤ _
  have hr := (norm_nonneg _).trans hw
  have hz : 0 ≤ α := by linarith [norm_nonneg (P-Q)]
  have he (i : Pair) : ‖edge i P-edge i Q‖ ≤ α := by
    rw [←edge_sub]
    linarith only [edge_le i h]
  rw [gravity_sub, gravity_sub M (pulls (Q+V)), gravity_sub]
  apply Tight.gravity_rows M (by positivity)
  · simp only [pulls, Prod.fst_sub, Prod.fst_add,Prod.snd_add,add_sub_add_comm]
    exact row_shift ha hp.ab hq.ab (edge_le .ab hw) (he .ab)
  · simp only [pulls, Prod.snd_sub,Prod.fst_sub,Prod.fst_add,Prod.snd_add,add_sub_add_comm]
    exact row_shift hb hp.bc hq.bc (edge_le .bc hw) (he .bc)
  simp only [pulls, Prod.snd_sub,Prod.fst_add,Prod.snd_add,add_sub_add_comm]
  exact row_shift hc hp.ac hq.ac (edge_le .ac hw) (he .ac)

end Ribbon.Sec

end Newton

end ThreeBody.Space
