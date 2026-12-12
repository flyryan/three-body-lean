module

public import ThreeBody.EqualGeometry

/-!
# Evolution of normalized squared area

Let D be the radial virial, I inertia and P the symmetric velocity tensor.
Set Z = 2 D - I tr P and ζ = 4 det(Gram) / I². For equal masses,
ζ' = -2 ζ Z / I and Z' ≥ I tr L - 2 V ≥ (1-ζ)V/5.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Form.cayley (M : Form) (x y : E) :
    ‖M.X x y‖^2 + ‖M.Y x y‖^2 = M.tr * M.Q x y - M.det * (‖x‖^2+‖y‖^2) := by
  rw [← M.sq_eval]
  unfold Form.tr Form.det Form.Q Form.sq
  ring

lemma Form.trace_identity (M : Form) (x y : E) :
    M.Q x y + M.Q (-y) x = (‖x‖^2+‖y‖^2)*M.tr := by
  simp only [Form.Q,Form.tr,norm_neg,inner_neg_left,real_inner_comm x y]
  ring

lemma Form.Jet.trace {R : ℝ → Form} {L : Form} {t : ℝ} (H : Jet R L t) :
    HasDerivAt (fun t => (R t).tr) (-((R t).tr)^2 + 2*(R t).det - L.tr) t := by
  convert! H.da.add H.dc using 1
  unfold Form.tr Form.det Form.flow Form.sq
  ring

namespace Motion
variable {ι : Type*} [Fintype ι] [Nonempty ι] {F : Euler ι}
variable {P : Path E} {T : ℝ} (H : Motion F T P) (U : Unaligned P T)
include H U

lemma det_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.detGram (2*(P.tensor t).tr*P.detGram t) t := by
  obtain ⟨J,V⟩ := H.virial U
  obtain ⟨hv,hw⟩ := H.rep V U ht
  have hx := H.dx t ht
  have hy := H.dy t ht
  convert! (hx.norm_sq.mul hy.norm_sq).sub ((hx.inner ℝ hy).pow 2) using 1
  rw [hv,hw]
  simp only [Path.detGram,Form.tr,Form.X,Form.Y,inner_add_right,inner_add_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm (P.x t) (P.y t)]
  ring

lemma zeta_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.zeta (-2*P.zeta t*P.excess t/P.I t) t := by
  have hi := H.I_pos ht
  convert! ((H.det_deriv U ht).const_mul 4).div
    ((H.inertia_deriv ht).pow 2) (pow_ne_zero 2 hi.ne') using 1
  unfold Path.zeta Path.excess
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma tensor_det {t : ℝ} (ht : t ∈ Ioo 0 T) :
    2*F.V (P.x t) (P.y t) =
      (P.tensor t).tr * P.radial t - (P.tensor t).det * P.I t := by
  obtain ⟨J,V⟩ := H.virial U
  obtain ⟨hv,hw⟩ := H.rep V U ht
  have hh := (P.tensor t).cayley (P.x t) (P.y t)
  rw [← hv,← hw,H.value_self V U ht,V.interior t ht] at hh
  rw [← H.zero t ht]
  exact hh

lemma excess_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.excess
      (P.excess t^2/P.I t + (P.I t * (F.force (P.x t) (P.y t)).tr -
       2*F.V (P.x t) (P.y t)) +
       4*(2*F.V (P.x t) (P.y t) - P.radial t^2/P.I t)) t := by
  have hi := H.I_pos ht
  obtain ⟨J,V⟩ := H.virial U
  have htr := (H.jet V U ht).trace
  convert! ((H.radial_deriv ht).const_mul 2).sub ((H.inertia_deriv ht).mul htr) using 1
  unfold Path.excess
  have h : (2*P.radial t-P.I t*(P.tensor t).tr)^2/P.I t - 4*(P.radial t^2/P.I t) =
      P.I t * (P.tensor t).tr^2 - 4*P.radial t*(P.tensor t).tr := by
    field_simp
    ring
  linarith only [h,H.tensor_det U ht]

omit U [Nonempty ι] in
lemma radial_energy {t : ℝ} (ht : t ∈ Ioo 0 T) (hi : 0 < P.I t) :
    P.radial t^2/P.I t ≤ 2*F.V (P.x t) (P.y t) := by
  let a := P.radial t / P.I t
  have h : a*P.radial t ≤ F.V (P.x t) (P.y t) + a^2 * P.I t / 2 := by
    have hz := H.zero t ht
    unfold Path.radial Path.I
    unfold Path.energy2 at hz
    linarith only [kinetic_square (P.x t) (P.v t) a,kinetic_square (P.y t) (P.w t) a,hz]
  unfold a at h
  field_simp at h ⊢
  linarith

lemma excess_initial {t : ℝ} (ht : t ∈ Ioo 0 T) :
    -2*P.radial t ≤ P.excess t := by
  obtain ⟨J,V⟩ := H.virial U
  have h1 := H.upper V U ht (P.x t) (P.y t)
  have h2 := H.upper V U ht (-P.y t) (P.x t)
  rw [norm_neg,add_comm (‖P.y t‖^2)] at h2
  have h3 : (‖P.x t‖^2+‖P.y t‖^2) / t ≤ 2*P.radial t := by
    rw [div_le_iff₀ ht.1,← V.interior t ht]
    have he := H.early V ht
    unfold Path.I at he
    linarith only [he]
  unfold Path.excess Path.I
  linarith only [h1,h2,h3,(P.tensor t).trace_identity (P.x t) (P.y t)]

end Motion

namespace Motion
variable {P : Path E} {T : ℝ} (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma excess_lower {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.I t * (equal.force (P.x t) (P.y t)).tr - 2*equal.V (P.x t) (P.y t)
      ≤ deriv P.excess t := by
  rw [(H.excess_deriv U ht).deriv]
  have hr := H.radial_energy ht (H.I_pos ht)
  linarith only [hr, div_nonneg (sq_nonneg (P.excess t)) (H.I_pos ht).le]

lemma area_force {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (1-P.zeta t)*equal.V (P.x t) (P.y t) ≤ 5*deriv P.excess t := by
  linarith only [(H.shape_bounds U ht).2.2.1,H.excess_lower U ht]

lemma excess_mono : MonotoneOn P.excess (Ioo 0 T) := by
  apply mono_open (fun _ ht => H.excess_deriv U ht)
  intro t ht
  rw [← (H.excess_deriv U ht).deriv]
  have hp := mul_nonneg (sub_nonneg.mpr (H.shape_bounds U ht).2.1)
    (equal.positive (H.reg t ht)).le
  linarith only [hp,H.area_force U ht]

lemma excess_nonneg {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 ≤ P.excess t := by
  have hlim : Tendsto (fun s => -2*P.radial s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using H.initial_limit.const_mul (-2)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  exact (H.excess_initial U hs').trans (H.excess_mono U hs' ht hs.2.le)

lemma area_nonincreasing : AntitoneOn P.zeta (Ioo 0 T) := by
  apply anti_open (fun _ ht => H.zeta_deriv U ht)
  intro t ht
  have hp := (H.shape_bounds U ht).1
  have he := H.excess_nonneg U ht
  have hi := H.I_pos ht
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le) he) hi.le

end Motion
end ThreeBody
