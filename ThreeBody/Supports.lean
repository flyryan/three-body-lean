module

public import ThreeBody.FlightCompare

/-! # Strict supporting lines in squared endpoint scale -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


lemma Form.Q_scale (R : Form) (s : ℝ) (x y : E) :
    R.Q (s • x) (s • y) = s^2 * R.Q x y := by
  simp only [Form.Q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right]
  ring

namespace Flight
variable (H : Flight D T P)
include H

lemma value_lb : P.I T/(2*T) ≤ P.spent D T T := by
  rw [div_le_iff₀ (by have := H.time; positivity)]
  rw [mul_comm (P.spent D T T)]
  exact H.initial_chord (right_mem_Ioc.mpr H.time)

lemma positive_cost : 0 < P.valueAt D T := by
  have hp := H.end_rank
  have hs : 0 < P.I T := Variational.independent.size hp
  have ht := H.time
  have h : P.h D T*T ≤ P.spent D T T := by
    have hl := H.radial_bound
    have he := H.value_lb
    rw [le_div_iff₀ ht] at hl
    rw [div_le_iff₀ (by positivity)] at he
    apply le_of_mul_le_mul_left _ ht
    unfold Path.spent at he ⊢
    linarith only [hl,he]
  have hg : 0 < P.spent D T T :=
    lt_of_lt_of_le (div_pos hs (by positivity)) H.value_lb
  unfold Path.spent at h hg
  unfold Path.valueAt
  linarith only [h,hg]

variable (G : Flight D T Q) {s : ℝ}
include G

omit G in
lemma end_regular_pos [Nonempty ι] : 0 < D.V (P.x T) (P.y T) :=
  Finset.sum_pos (fun i _ => div_pos (D.pos i) (H.end_reg i)) Finset.univ_nonempty

omit G in
lemma support_eq (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    balance D P Q T T =
    2*Q.valueAt D T-2*P.valueAt D T-(s^2-1)*P.radial T := by
  unfold balance comparison Path.valueAt
  rw [hx,hy,Form.Q_scale,H.radial_form]
  ring

lemma support (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    2*P.valueAt D T+(s^2-1)*P.radial T ≤ 2*Q.valueAt D T := by
  linarith only [H.support_eq hx hy,H.end_nonneg G]

lemma strict_support [Nonempty ι] (hs : 0 < s) (hne : s ≠ 1)
    (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    2*P.valueAt D T+(s^2-1)*P.radial T < 2*Q.valueAt D T := by
  by_contra! hh
  have hl := H.end_locked G (by linarith only [H.support_eq hx hy,hh])
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := hl.lengths i
  rw [hx,hy] at he
  have h := D.sep_scale (LinearIsometryEquiv.refl ℝ E) hs (P.x T) (P.y T) i
  exact hne (mul_right_cancel₀ (show D.sep (P.x T) (P.y T) i ≠ 0 from (H.end_reg i).ne')
    (h.symm.trans (he.trans (one_mul _).symm)))

theorem radial_growth [Nonempty ι] (hs : 1 < s)
    (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    s^2*P.radial T < Q.radial T := by
  have hp : 0 < s := one_pos.trans hs
  have hx' : P.x T = s⁻¹ • Q.x T := by rw [hx,inv_smul_smul₀ hp.ne']
  have hy' : P.y T = s⁻¹ • Q.y T := by rw [hy,inv_smul_smul₀ hp.ne']
  have h1 := H.strict_support G hp hs.ne' hx hy
  have h2 := G.support H hx' hy'
  field_simp at h2
  apply lt_of_mul_lt_mul_left _ (by nlinarith only [hs] : 0 ≤ s^2-1)
  linarith only [h2,mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hp)]

end Flight

end ThreeBody
