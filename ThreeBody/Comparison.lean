module

public import ThreeBody.Riccati

/-!
# Two zero-energy arcs on one clock

The derivative of the comparison function is a sum of squares and the
nonnegative potential defect. Only the reference arc needs full rank.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def comparison (P Q : Path E) (J K : ℝ → ℝ) (t : ℝ) :=
  4 * K t - 3 * J t - (P.tensor t).Q (Q.x t) (Q.y t)

def residual (P Q : Path E) (t : ℝ) :=
  ‖(P.tensor t).X (Q.x t) (Q.y t) - Q.v t‖^2 +
  ‖(P.tensor t).Y (Q.x t) (Q.y t) - Q.w t‖^2

lemma tri_sq (x y : E) : ‖x-y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
  have h := sq_nonneg ‖x+y‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  linarith

lemma end_error (x y u v : E) (s : ℝ) :
    ‖x - s • y‖^2 ≤ 2*(‖u-x‖^2 + s^2*‖v-y‖^2) ∨ u ≠ s • v := by
  by_cases he : u = s • v
  · left
    have h := tri_sq (s • (v-y)) (u-x)
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    rw [show s • (v-y) - (u-x) = x - s • y by rw [he]; module] at h
    linarith
  · exact Or.inr he

variable [Nonempty ι] {D : Euler ι} {T : ℝ} {P Q : Path E} {J K : ℝ → ℝ}

namespace Motion
variable (H : Motion D T P) (V : Virial T P J) (U : Unaligned P T)
variable (G : Motion D T Q) (W : Virial T Q K)
include H V U G W

lemma compare_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (comparison P Q J K)
      (D.defect (P.x t) (P.y t) (Q.x t) (Q.y t) + residual P Q t) t := by
  have h1 := H.virial_deriv V ht
  have h2 := G.virial_deriv W ht
  have h3 := (H.jet V U ht).pair (G.dx t ht) (G.dy t ht)
  have he := G.zero t ht
  unfold Path.energy2 at he
  convert! ((h2.const_mul 4).sub (h1.const_mul 3)).sub h3 using 1
  simp only [Euler.defect, residual,Form.flow_eval,norm_sub_sq_real]
  linarith only [he]

lemma increasing : MonotoneOn (comparison P Q J K) (Ioo 0 T) :=
  mono_open (fun _ ht => H.compare_deriv V U G W ht)
    (fun t ht => add_nonneg (D.defect_nonneg (H.reg t ht) (G.reg t ht))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma compare_nonneg {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 ≤ comparison P Q J K t := by
  have hl : Tendsto (fun a => 2*K a - 3*J a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [W.initial,V.initial,mul_zero, sub_zero] using
      ((cont_right H.time W.cont).const_mul 2).sub ((cont_right H.time V.cont).const_mul 3)
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
  have has : a ∈ Ioo 0 T := ⟨ha.1,ha.2.trans ht.2⟩
  apply le_trans _ (H.increasing V U G W has ht ha.2.le)
  have hu := H.upper V U has (Q.x a) (Q.y a)
  have hh : (P.tensor a).Q (Q.x a) (Q.y a) ≤ 2*K a := by
    apply hu.trans
    rw [div_le_iff₀ ha.1]
    have hs := G.early W has
    unfold Path.I at hs
    linarith
  unfold comparison
  linarith only [hh]

omit U [Nonempty ι] in
lemma difference_bound {s : ℝ} (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (‖Q.x t - s • P.x t‖^2 + ‖Q.y t - s • P.y t‖^2)/(T-t)
      ≤ 4*((K T-K t) + s^2*(J T-J t)) := by
  rw [div_le_iff₀ (sub_pos.mpr ht.2)]
  have h1 := (end_error (Q.x t) (P.x t) _ _ s).resolve_right (not_not.mpr hx)
  have h2 := (end_error (Q.y t) (P.y t) _ _ s).resolve_right (not_not.mpr hy)
  have h3 := H.chord V ht.1.le le_rfl ht.2
  have h4 := G.chord W ht.1.le le_rfl ht.2
  linarith only [h1,h2,h4,mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]

lemma compare_point {s : ℝ} (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    comparison P Q J K t ≤ 4*K t - (3+s^2)*J t + s^2*(T-t)*P.energy2 t +
      8*((K T-K t) + s^2*(J T-J t)) := by
  let x := Q.x t - s • P.x t
  let y := Q.y t - s • P.y t
  have hl := H.lower V U ht x y
  have h1 := Form.cross_bound (sub_pos.mpr ht.2) (P.v t) x s
  have h2 := Form.cross_bound (sub_pos.mpr ht.2) (P.w t) y s
  have h3 := H.difference_bound V G W hx hy ht
  obtain ⟨hv,hw⟩ := H.rep V U ht
  have he := (P.tensor t).endpoint_expand s (P.x t) (P.y t) (Q.x t) (Q.y t)
  rw [H.value_self V U ht, ← hv, ← hw] at he
  unfold comparison Path.energy2
  simp only [x,y] at h1 h2 hl
  rw [neg_div,add_div] at hl
  rw [add_div] at h3
  linarith only [he,h1,h2,h3,hl]

lemma compare_sample {s : ℝ} (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T)
    {a : ℝ} (ha : a ∈ Ioo 0 T) :
    comparison P Q J K a ≤ 4*K T - (3+s^2)*J a +
      10*s^2*(J T-J a) + 8*(K T-K a) := by
  obtain ⟨t,ht,he⟩ := H.speed_sample V ha.1.le le_rfl ha.2
  have hs : t ∈ Ioo 0 T := ⟨ha.1.trans ht.1,ht.2⟩
  have ha' := Ioo_subset_Icc_self ha
  have ht' := Ioo_subset_Icc_self hs
  have hj := (H.J_mono V ha' ht' ht.1).le
  have hk := (G.J_mono W ha' ht' ht.1).le
  have hk' := (G.J_mono W ht' (right_mem_Icc.mpr H.time.le) ht.2).le
  have hspeed : (T-t)*P.energy2 t ≤ 2*(J T-J a) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1.le _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (H.increasing V U G W ha hs ht.1.le).trans ((H.compare_point V U G W hx hy hs).trans ?_)
  linarith only [hk,hk',hj,mul_le_mul_of_nonneg_left hj (sq_nonneg s),
    mul_le_mul_of_nonneg_left hspeed (sq_nonneg s)]

/-- Upper limit from common endpoint up to scale, even at a terminal binary. -/
lemma compare_upper {s : ℝ} (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    comparison P Q J K t ≤ 4*K T - (3+s^2)*J T := by
  let f (a : ℝ) := 4*K T - (3+s^2)*J a + 10*s^2*(J T-J a) + 8*(K T-K a)
  have hc : ContinuousOn f (Icc 0 T) := by
    have hj := V.cont
    have hk := W.cont
    unfold f
    fun_prop
  have hval : f T = 4*K T - (3+s^2)*J T := by unfold f; ring
  rw [← hval]
  apply ge_of_tendsto (cont_left H.time hc)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
  have ha' : a ∈ Ioo 0 T := ⟨ht.1.trans ha.1,ha.2⟩
  exact (H.increasing V U G W ht ha' ha.1.le).trans (H.compare_sample V U G W hx hy ha')

theorem terminal {s : ℝ} (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    (3+s^2)*J T ≤ 4*K T := by
  obtain ⟨t,h1,h2⟩ := exists_between H.time
  exact sub_nonneg.mp ((H.compare_nonneg V U G W ⟨h1,h2⟩).trans
    (H.compare_upper V U G W hx hy ⟨h1,h2⟩))

end Motion
end ThreeBody
