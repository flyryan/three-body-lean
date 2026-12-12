module

public import ThreeBody.FlightGraph
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # A quantitative speed bound for a nonnegative inward dilation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E} {Z : ℕ → Path E} {M : ℝ}


namespace Form

def complement (R : Form) (T : ℝ) : Form :=
  ⟨1 - T*R.a,-T*R.b,1 - T*R.c⟩

lemma complement_eval (R : Form) (u v : E) :
    (R.complement T).Q u v = ‖u‖^2+‖v‖^2-T*R.Q u v := by
  unfold Q complement
  ring

lemma complement_sq (R : Form) (u v : E) :
    T^2*R.sq.Q u v = ‖u‖^2+‖v‖^2-2*(R.complement T).Q u v +
      (R.complement T).sq.Q u v := by
  unfold Q complement sq
  ring

lemma sq_trace (A : Form) (u v : E) :
    A.sq.Q u v = (A.a+A.c)*A.Q u v-(A.a*A.c-A.b^2)*(‖u‖^2+‖v‖^2) := by
  unfold Q sq
  ring

lemma trace_bound (A : Form) (u v : E)
    (h : ∀ s t : ℝ, 0 ≤ A.a*s^2+2*A.b*s*t+A.c*t^2) :
    (A.a+A.c)*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) ≤ (‖u‖^2+‖v‖^2)*A.Q u v := by
  unfold Q
  linarith only [h (‖u‖^2) ⟪u,v⟫,h ⟪u,v⟫ (‖v‖^2)]

lemma psd_coefficients (A : Form) (hp : 0 < ‖p‖^2)
    (h : ∀ u v : E, 0 ≤ A.Q u v) (s t : ℝ) :
    0 ≤ A.a*s^2+2*A.b*s*t+A.c*t^2 := by
  apply nonneg_of_mul_nonneg_left _ hp
  have hl := h (s • p) (t • p)
  simp only [Q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at hl
  linarith only [hl]

lemma psd_det (A : Form) (h : ∀ s t : ℝ, 0 ≤ A.a*s^2+2*A.b*s*t+A.c*t^2) :
    0 ≤ A.a*A.c-A.b^2 := by
  have hd : discrim A.a (2*A.b) A.c ≤ 0 := by
    apply discrim_le_zero
    intro x
    linarith only [h x 1]
  unfold discrim at hd
  linarith only [hd]

end Form

namespace Flight

/-- A positive-dilation trajectory with a long time to go must begin slowly.
Only the endpoint Gram matrix enters the right side. -/
theorem speed_bound (H : Flight D T P) (hd : 0 ≤ P.radial T) :
    T^2 * P.energy2 T ≤ P.I T + (P.I T)^3/P.detGram T := by
  let R := P.tensor T
  let A := R.complement T
  let x := P.x T
  let y := P.y T
  have hi : 0 ≤ P.I T := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hx : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro he
    have hh := H.end_rank
    change P.x T = 0 at he
    simp [Path.detGram,he] at hh))
  have hf (u v : E) : 0 ≤ A.Q u v := by
    unfold A
    rw [Form.complement_eval]
    exact sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ H.time).mp (H.end_upper u v))
  have hc := A.psd_coefficients hx hf
  have hr : A.Q x y ≤ P.I T := by
    unfold A R x y
    rw [Form.complement_eval,H.radial_form]
    exact sub_le_self _ (mul_nonneg H.time.le hd)
  have ht : (A.a+A.c)*P.detGram T ≤ P.I T*P.I T :=
    (A.trace_bound x y hc).trans (mul_le_mul_of_nonneg_left hr hi)
  have hs : A.sq.Q x y ≤ (P.I T)^3/P.detGram T := by
    rw [Form.sq_trace]
    apply le_trans (sub_le_self _ (mul_nonneg (A.psd_det hc) hi))
    rw [le_div_iff₀ H.end_rank]
    linarith only [mul_le_mul_of_nonneg_right ht (hf x y),
      mul_le_mul_of_nonneg_left hr (mul_nonneg hi hi)]
  rw [Path.energy2,H.end_rep.1,H.end_rep.2,← Form.sq_eval,Form.complement_sq]
  change P.I T-2*A.Q x y+A.sq.Q x y ≤ _
  linarith only [hf x y,hs]

end Flight

end ThreeBody
