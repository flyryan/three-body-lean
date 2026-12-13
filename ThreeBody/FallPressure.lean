module

public import ThreeBody.GravityFloor

/-! # A lower bound on the speed of every fall of bounded diameter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

theorem Contact.tensor_drop (H : Contact M T q v) (hf : M.Represents F)
    (hd : ∀ s ∈ Ico 0 T, ‖distances (q s)‖ ≤ d)
    (ht : t ∈ Ico 0 T) (x y : E) :
    ((massColumns F q v).tensor t).Q x y +
      pullFloor M d * (‖x‖^2+‖y‖^2) * t ≤ 0 := by
  let P := massColumns F q v
  let z := pullFloor M d * (‖x‖^2+‖y‖^2)
  have K := H.arc hf
  have hm : AntitoneOn (fun s => (P.tensor s).Q x y + z*s) (Ico 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      ((K.fixed_cont x y).add (continuousOn_const.mul continuousOn_id))
    · rw [interior_Ico]
      intro u hu
      exact (((K.fan.jet hu).fixed x y).add ((hasDerivAt_id' u).const_mul z)).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro u hu
    have hj := ((K.fan.jet hu).fixed x y).add ((hasDerivAt_id' u).const_mul z)
    change deriv ((fun s => (P.tensor s).Q x y) + fun s => z*s) u ≤ 0
    rw [hj.deriv,Euler.matrix_zero,mul_one]
    have hg : z ≤ (F.frame.force (P.x u) (P.y u)).Q x y :=
      force_floor hf (H.rank u (Ioo_subset_Ico_self hu)) (hd u (Ioo_subset_Ico_self hu)) x y
    dsimp [P] at hg
    linarith only [hg,sq_nonneg ‖((massColumns F q v).tensor u).X x y‖,
      sq_nonneg ‖((massColumns F q v).tensor u).Y x y‖]
  have h := hm K.start ht ht.1
  simp only [mul_zero,add_zero] at h
  exact h.trans (K.initial x y)

lemma speed_gain {x y u w : E} (hp : 0 ≤ k)
    (hz : ⟪x,u⟫ + ⟪y,w⟫ + (k * (‖x‖^2 + ‖y‖^2)) ≤ 0) :
    k^2 * (‖x‖^2 + ‖y‖^2) ≤ ‖u‖^2 + ‖w‖^2 := by
  have hx := sq_nonneg ‖k • x+u‖
  have hy := sq_nonneg ‖k • y+w‖
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at hx hy
  linarith only [hx,hy,mul_nonpos_of_nonneg_of_nonpos hp hz]

theorem Contact.speed_floor (H : Contact M T q v) (hd : 0 < d)
    (hb : ∀ s ∈ Ico 0 T, ‖distances (q s)‖ ≤ d) (ht : t ∈ Ico 0 T) :
    (pullFloor M d*t)^2 * M.spread (q t) ≤ M.spread (v t) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  let P := massColumns F q v
  have hz := H.tensor_drop hf hb ht (P.x t) (P.y t)
  rw [(H.arc hf).radial_form ht,Path.radial,mul_right_comm (pullFloor M d)] at hz
  rw [M.spread_eq hf,M.spread_eq hf]
  exact speed_gain (mul_nonneg (pullFloor_pos M hd).le ht.1) hz

end ThreeBody.Release
