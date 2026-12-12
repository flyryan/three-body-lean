module

public import ThreeBody.Quadratic
public import ThreeBody.Action
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Collision arcs and elementary scalar estimates

Time is physical. The equations are only required on the open arc. A finite
virial extension stores two scalar limits, never the endpoint velocities.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody

lemma mono_closed {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).deriv.symm ▸ hp t ht

lemma mono_open {a b : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    MonotoneOn f (Ioo a b) := by
  have hf : DifferentiableOn ℝ f (Ioo a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hf.continuousOn (hf.mono interior_subset)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact hp _ (interior_subset ht)

lemma anti_open {a b : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Ioo a b, g t ≤ 0) :
    AntitoneOn f (Ioo a b) := by
  have hf : DifferentiableOn ℝ f (Ioo a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hf.continuousOn (hf.mono interior_subset)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact hp _ (interior_subset ht)

lemma const_open {a b : ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    f u = f v := by
  have hm := mono_open (g := fun _ => 0) hd (fun _ _ => le_rfl)
  have ha := anti_open (g := fun _ => 0) hd (fun _ _ => le_rfl)
  rcases le_total u v with h|h
  · exact le_antisymm (hm hu hv h) (ha hu hv h)
  · exact le_antisymm (ha hv hu h) (hm hv hu h)

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Euler (Path)
namespace Euler.Path

def I (P : Path E) (t : ℝ) := ‖P.x t‖^2 + ‖P.y t‖^2
def radial (P : Path E) (t : ℝ) := ⟪P.x t, P.v t⟫ + ⟪P.y t,P.w t⟫
def energy2 (P : Path E) (t : ℝ) := ‖P.v t‖^2 + ‖P.w t‖^2
def detGram (P : Path E) (t : ℝ) := ‖P.x t‖^2 * ‖P.y t‖^2 - ⟪P.x t,P.y t⟫^2

end Euler.Path

/-- Collision-free on the open arc. A binary can lie at the right endpoint. -/
structure Motion (D : Euler ι) (T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  x0 : P.x 0 = 0
  y0 : P.y 0 = 0
  xc : ContinuousOn P.x (Icc 0 T)
  yc : ContinuousOn P.y (Icc 0 T)
  reg : ∀ t ∈ Ioo 0 T, D.Regular (P.x t) (P.y t)
  dx : ∀ t ∈ Ioo 0 T, HasDerivAt P.x (P.v t) t
  dy : ∀ t ∈ Ioo 0 T, HasDerivAt P.y (P.w t) t
  dv : ∀ t ∈ Ioo 0 T,
    HasDerivAt P.v (-(D.force (P.x t) (P.y t)).X (P.x t) (P.y t)) t
  dw : ∀ t ∈ Ioo 0 T,
    HasDerivAt P.w (-(D.force (P.x t) (P.y t)).Y (P.x t) (P.y t)) t
  zero : ∀ t ∈ Ioo 0 T, P.energy2 t = 2 * D.V (P.x t) (P.y t)

def Unaligned (P : Path E) (T : ℝ) := ∀ t ∈ Ioo 0 T, 0 < P.detGram t

structure Virial (T : ℝ) (P : Path E) (J : ℝ → ℝ) : Prop where
  cont : ContinuousOn J (Icc 0 T)
  interior : ∀ t ∈ Ioo 0 T, J t = P.radial t
  initial : J 0 = 0

namespace Motion
variable {D : Euler ι} {P : Path E} {T : ℝ} (H : Motion D T P)
include H

lemma inertia_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.I (2 * P.radial t) t := by
  convert! (H.dx t ht).norm_sq.add (H.dy t ht).norm_sq using 1
  unfold Path.radial
  ring

lemma radial_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.radial (D.V (P.x t) (P.y t)) t := by
  have h1 := (H.dx t ht).inner ℝ (H.dv t ht)
  have h2 := (H.dy t ht).inner ℝ (H.dw t ht)
  convert! h1.add h2 using 1
  have h := D.force_self (H.reg t ht)
  rw [Form.eval_inner] at h
  simp only [real_inner_self_eq_norm_sq,inner_neg_right]
  have he := H.zero t ht
  unfold Path.energy2 at he
  linarith only [he,h]

lemma inertia_cont : ContinuousOn P.I (Icc 0 T) :=
  (H.xc.norm.pow 2).add (H.yc.norm.pow 2)

lemma inertia_zero : P.I 0 = 0 := by simp [Path.I,H.x0,H.y0]

lemma radial_mono [Nonempty ι] : StrictMonoOn P.radial (Ioo 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht => (H.radial_deriv ht).continuousAt.continuousWithinAt
  intro t ht
  rw [(H.radial_deriv (interior_subset ht)).deriv]
  exact D.positive (H.reg _ (interior_subset ht))

lemma I_pos [Nonempty ι] {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < P.I t := by
  by_cases hx : P.x t = 0
  · have hy : P.y t ≠ 0 := by
      intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := H.reg t ht i
      simp [hx,h] at this
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hy))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)

lemma radial_pos [Nonempty ι] {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < P.radial t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope P.I (fun x => 2 * P.radial x) ht.1
    (H.inertia_cont.mono (Icc_subset_Icc_right ht.2.le))
    (fun _ hu => H.inertia_deriv ⟨hu.1,hu.2.trans ht.2⟩)
  rw [H.inertia_zero, sub_zero,sub_zero] at he
  have hpos := (H.I_pos ht)
  have hl : 0 < P.radial c := by linarith only [he, div_pos hpos ht.1]
  exact hl.trans (H.radial_mono ⟨hc.1,hc.2.trans ht.2⟩ ht hc.2)

variable {J : ℝ → ℝ} (V : Virial T P J)
include V

lemma virial_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt J (D.V (P.x t) (P.y t)) t := by
  apply (H.radial_deriv ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact V.interior x hx

lemma J_mono [Nonempty ι] : StrictMonoOn J (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) V.cont
  rw [interior_Icc]
  intro t ht
  rw [(H.virial_deriv V ht).deriv]
  exact D.positive (H.reg t ht)

lemma J_pos [Nonempty ι] : 0 < J T := by
  rw [← V.initial]
  exact H.J_mono V (left_mem_Icc.mpr H.time.le) (right_mem_Icc.mpr H.time.le) H.time

lemma speed_sample {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ∃ t ∈ Ioo a b, (b-a)*P.energy2 t = 2*(J b-J a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope J
    (fun t => D.V (P.x t) (P.y t)) hab (V.cont.mono (Icc_subset_Icc ha hb))
    (fun _ hx => H.virial_deriv V ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
  refine ⟨t,ht,?_⟩
  rw [H.zero t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩, he]
  have h := sub_pos.mpr hab
  field_simp

end Motion

lemma chord_estimate {x y v w : ℝ → E} {J : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hj : ContinuousOn J (Icc a b))
    (dx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Ioo a b, HasDerivAt y (w t) t)
    (dj : ∀ t ∈ Ioo a b, HasDerivAt J ((‖v t‖^2 + ‖w t‖^2)/2) t) :
    ‖x b - x a‖^2 + ‖y b - y a‖^2 ≤ 2*(b-a)*(J b-J a) := by
  let u := x b - x a
  let z := y b - y a
  let r := b-a
  let f (t : ℝ) := 2*r^2*J t + (‖u‖^2+‖z‖^2)*t - 2*r*(⟪u,x t⟫ + ⟪z,y t⟫)
  have hc : ContinuousOn f (Icc a b) :=
    ((continuousOn_const.mul hj).add (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul ((continuousOn_const.inner hx).add (continuousOn_const.inner hy)))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt f (‖u - r • v t‖^2 + ‖z - r • w t‖^2) t := by
    have hu := (hasDerivAt_const t u).inner ℝ (dx t ht)
    have hz := (hasDerivAt_const t z).inner ℝ (dy t ht)
    convert! (((dj t ht).const_mul (2*r^2)).add
      ((hasDerivAt_id' t).const_mul (‖u‖^2+‖z‖^2))).sub
      ((hu.add hz).const_mul (2*r)) using 1
    simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul, Real.norm_eq_abs,
      mul_pow,sq_abs,inner_zero_left]
    ring
  have hle := mono_closed hc hd (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hu : ⟪u,x b⟫ - ⟪u,x a⟫ = ‖u‖^2 := by
    rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq _
  have hz : ⟪z,y b⟫ - ⟪z,y a⟫ = ‖z‖^2 := by
    rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq _
  change ‖u‖^2 + ‖z‖^2 ≤ 2*(b-a)*(J b-J a)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold f r at hle
  linarith only [hle,congrArg (fun t => (b-a)*t) hu,congrArg (fun t => (b-a)*t) hz]

namespace Motion
variable {D : Euler ι} {P : Path E} {T : ℝ} (H : Motion D T P) {J : ℝ → ℝ}
include H

lemma chord (V : Virial T P J) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) :
    ‖P.x b - P.x a‖^2 + ‖P.y b - P.y a‖^2 ≤ 2*(b-a)*(J b-J a) := by
  have hsub := Icc_subset_Icc ha hb
  have hi (t : ℝ) (ht : t ∈ Ioo a b) : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  apply chord_estimate hab (H.xc.mono hsub) (H.yc.mono hsub) (V.cont.mono hsub)
    (fun t ht => H.dx t (hi t ht)) (fun t ht => H.dy t (hi t ht))
  intro t ht
  change HasDerivAt J (P.energy2 t / 2) t
  rw [H.zero t (hi t ht),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact H.virial_deriv V (hi t ht)

lemma early (V : Virial T P J) {t : ℝ} (ht : t ∈ Ioo 0 T) : P.I t ≤ 2*t*J t := by
  simpa only [Path.I,H.x0,H.y0,V.initial,sub_zero] using H.chord V le_rfl ht.2.le ht.1

end Motion
end ThreeBody
