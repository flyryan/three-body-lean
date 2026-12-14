module

public import ThreeBody.SpaceNewtonSecVariationShift

/-! # Fixed mass and gravitational offsets in both trajectories. -/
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

lemma delta_gravity (hn : Tight.Nearby L₀ δ M) (hl : L₀.Matches M₀)
    (hp : ‖P-Q‖ ≤ ρ) :
    ‖(gravity M P-gravity M₀ P)-(gravity M Q-gravity M₀ Q)‖ ≤ 2*(δ:ℝ)*ρ := by
  rw [sub_sub_sub_comm,gravity_sub,gravity_sub]
  unfold Tight.Nearby at hn
  rw [hl.1,hl.2.1,hl.2.2] at hn
  let a := M.G*M.m₁-M₀.G*M₀.m₁
  let b := M.G*M.m₂-M₀.G*M₀.m₂
  let c := M.G*M.m₃-M₀.G*M₀.m₃
  have h {x : ℝ} {u : E} (hx : |x| ≤ (δ:ℝ)) (hu : ‖u‖ ≤ ρ) : ‖x • u‖ ≤ (δ:ℝ)*ρ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hx hu (norm_nonneg _) ((abs_nonneg _).trans hx)
  have he (Z : Triple3) :
      gravity M Z-gravity M₀ Z =
       (b • Z.1 + c • Z.2.2, c • Z.2.1 - a • Z.1, -(a • Z.2.2)-b • Z.2.1) := by
    simp only [gravity,a,b,c,Prod.mk_sub_mk]
    congr 1
    · module
    congr 1 <;> module
  rw [he, two_mul,add_mul]
  obtain ⟨hu,hv,hw⟩ := split_bound hp
  apply join_bound
  · exact (norm_add_le _ _).trans (add_le_add (h hn.2.1 hu) (h hn.2.2 hw))
  · exact (norm_sub_le _ _).trans (add_le_add (h hn.2.2 hv) (h hn.1 hu))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (h hn.1 hw) (h hn.2.1 hv)

lemma change_sec (hn : Tight.Nearby L₀ δ M) (hl : L₀.Matches M₀)
    (hp : Apart P (1/128)) (hq : Apart Q (1/128))
    (h : ‖P-Q‖ ≤ 2*α) (hc : Bound α 1 1 x y) :
    ‖x^2 • (M.accel P-M₀.accel P)-y^2 • (M.accel Q-M₀.accel Q)‖ ≤
      10^8*(δ:ℝ)*α := by
  have ht : 0 ≤ α := by linarith [norm_nonneg (P-Q)]
  have hd := (abs_nonneg _).trans hn.1
  have hk : ‖pulls P-pulls Q‖ ≤ 16777216*α := by
    obtain ⟨ha,hb,hc⟩ := split_bound (gaps_close h)
    have eh {u v : E} (hu : 1/128 ≤ ‖u‖) (hv : 1/128 ≤ ‖v‖)
        (he : ‖u-v‖ ≤ 2*(2*α)) : ‖pull u - pull v‖ ≤ 16777216*α := by
      refine (pull_lip (by norm_num : (0:ℝ) < 1/128) hu hv).trans ?_
      rw [div_le_iff₀ (by norm_num)]
      linarith only [he]
    exact join_bound (eh hp.1 hq.1 ha) (eh hp.2.1 hq.2.1 hb) (eh hp.2.2 hq.2.2 hc)
  have H : Bound α (32768*δ) (33554432*δ) (M.accel P-M₀.accel P) (M.accel Q-M₀.accel Q) := by
    have hh {Z : Triple3} (h : Apart Z (1/128)) := hn.accel hl (by norm_num : (0:ℝ) < 1/128) h
    refine ⟨(hh hp).trans_eq (by ring),(hh hq).trans_eq (by ring),?_⟩
    exact (delta_gravity hn hl hk).trans_eq (by ring)
  rw [sq,sq]
  exact ((hc.mul hc).smul H).rise.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) ht)

end Ribbon.Sec

end Newton

end ThreeBody.Space
