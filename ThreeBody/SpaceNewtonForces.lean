module

public import ThreeBody.SpaceNewtonGravity

/-! # Newtonian acceleration stability on an ordinary tube -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

lemma gaps_close (hp : ‖P-Q‖ ≤ ρ) : ‖gaps P - gaps Q‖ ≤ 2*ρ := by
  have h {x y u v : E} (h₁ : ‖x-y‖ ≤ ρ) (h₂ : ‖u-v‖ ≤ ρ) :
      ‖(x-u)-(y-v)‖ ≤ 2*ρ := by
    rw [sub_sub_sub_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  obtain ⟨a,b,c⟩ := split_bound hp
  exact join_bound (h b a) (h c b) (h c a)

lemma Apart.weaken (hp : Apart P x) (h : d ≤ x) : Apart P d :=
  ⟨h.trans hp.1,h.trans hp.2.1,h.trans hp.2.2⟩

lemma Apart.move (hp : Apart P (d+2*ρ)) (h : ‖Q-P‖ ≤ ρ) : Apart Q d := by
  have ha {u v : E} (hv : d+2*ρ ≤ ‖v‖) (hc : ‖u-v‖ ≤ 2*ρ) : d ≤ ‖u‖ := by
    have hn := norm_le_norm_sub_add v u
    rw [norm_sub_rev v] at hn
    linarith
  obtain ⟨a,b,c⟩ := split_bound (gaps_close h)
  exact ⟨ha hp.1 a,ha hp.2.1 b,ha hp.2.2 c⟩

def rate (M : Masses) (d : ℝ) := 4 * (M.G * M.total) / d^3

lemma rate_nonneg (M : Masses) (hd : 0 < d) : 0 ≤ rate M d := by
  have := M.grav
  have := M.total_pos
  unfold rate
  positivity

theorem accel_lip (M : Masses) (hd : 0 < d) (hp : Apart P d)
    (hq : Apart Q d) (h : ‖P-Q‖ ≤ ρ) :
    ‖M.accel P - M.accel Q‖ ≤ rate M d * ρ := by
  have he {a b : E} (ha : d ≤ ‖a‖) (hb : d ≤ ‖b‖) (hc : ‖a-b‖ ≤ 2*ρ) :
      ‖pull a - pull b‖ ≤ 2 * (2*ρ) / d^3 :=
    (pull_lip hd ha hb).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity))
  obtain ⟨a,b,c⟩ := split_bound (gaps_close h)
  have hl : ‖pulls P - pulls Q‖ ≤ 2 * (2*ρ) / d^3 :=
    join_bound (he hp.1 hq.1 a) (he hp.2.1 hq.2.1 b) (he hp.2.2 hq.2.2 c)
  exact (gravity_lip M hl).trans_eq (by unfold rate; ring)

end Newton

end ThreeBody.Space
