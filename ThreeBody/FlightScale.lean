module

public import ThreeBody.Supports

/-! # Rescaling direct arcs while retaining the terminal velocities -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


def Euler.Path.stretch (P : Path E) (a b : ℝ) := P.reframe (LinearIsometryEquiv.refl ℝ E) a b

namespace Euler.Path
variable {a b : ℝ} (P : Path E)

lemma stretch_x (he : b*T = S) : (P.stretch a b).x T = a • P.x S := by
  simp [stretch,reframe,he]
lemma stretch_y (he : b*T = S) : (P.stretch a b).y T = a • P.y S := by
  simp [stretch,reframe,he]

lemma stretch_radial (he : b*T = S) : (P.stretch a b).radial T = (a^2*b)*P.radial S := by
  simp [radial,stretch,reframe,he,real_inner_smul_left,real_inner_smul_right]
  ring

lemma stretch_h (ha : 0 < a) (he : b*T = S) (hlaw : a^3*b^2 = 1) :
    (P.stretch a b).h D T = P.h D S / a := by
  have hv := D.V_scale (LinearIsometryEquiv.refl ℝ E) ha (P.x S) (P.y S)
  rw [h,h,stretch_x P he,stretch_y P he]
  change D.V (a • P.x S) (a • P.y S) = _ at hv
  rw [hv]
  simp [energy2,stretch,reframe,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  linear_combination (‖P.v S‖^2+‖P.w S‖^2) * hlaw

lemma stretch_cost (ha : 0 < a) (he : b*T = S) (hlaw : a^3*b^2 = 1) :
    (P.stretch a b).valueAt D T = (a^2*b)*P.valueAt D S := by
  rw [valueAt,stretch_radial P he,stretch_h P ha he hlaw,valueAt]
  calc
    _ = 2 * (a^2*b*P.radial S)-3*P.h D S/a*T := by ring
    _ = a^2*b*(2*P.radial S-3*P.h D S*S) := by
      have he' : a^3*b*S = T := by rw [← he]; linear_combination T*hlaw
      field_simp
      linear_combination 3 * P.h D S * he'

end Euler.Path

namespace Flight
variable {a b : ℝ} (H : Flight D S P)
include H

theorem stretch (ha : 0 < a) (hb : 0 < b) (he : b*T = S) (hlaw : a^3*b^2 = 1) :
    Flight D T (P.stretch a b) := by
  let R := LinearIsometryEquiv.refl ℝ E
  have ht : 0 < T := pos_of_mul_pos_right (he.trans_gt H.time) hb.le
  have maps : MapsTo (fun t => b*t) (Icc 0 T) (Icc 0 S) :=
    fun _ hx => ⟨mul_nonneg hb.le hx.1, (mul_le_mul_of_nonneg_left hx.2 hb.le).trans_eq he⟩
  have hi (t : ℝ) (hx : t ∈ Ioo 0 T) : b*t ∈ Ioo 0 S :=
    ⟨mul_pos hb hx.1,(mul_lt_mul_of_pos_left hx.2 hb).trans_eq he⟩
  have hc {x : ℝ → E} (hx : ContinuousOn x (Icc 0 S)) :
      ContinuousOn (fun t => a • R (x (b*t))) (Icc 0 T) :=
    continuousOn_const.smul (R.continuous.comp_continuousOn
      (hx.comp (continuousOn_const.mul continuousOn_id) maps))
  have hlim : Tendsto (fun t => b*t) (𝓝[<] T) (𝓝[<] S) := by
    rw [← he]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).const_mul b,
       by filter_upwards [self_mem_nhdsWithin] with t h; exact mul_lt_mul_of_pos_left h hb⟩
  have hl {v : ℝ → E} (hv : Tendsto v (𝓝[<] S) (𝓝 (v S))) :
      Tendsto (fun t => (a*b) • R (v (b*t))) (𝓝[<] T) (𝓝 ((a*b) • R (v (b*T)))) := by
    rw [he]
    exact (R.continuous.continuousAt.tendsto.comp (hv.comp hlim)).const_smul (a*b)
  change Flight D T (P.reframe R a b)
  refine ⟨ht,by simp [Path.reframe,H.x0],by simp [Path.reframe,H.y0],
    hc H.xc,hc H.yc,hl H.vl,hl H.wl,?_,?_⟩
  · intro t h
    have hd := H.flow _ (hi t h)
    have hr : D.Regular ((P.reframe R a b).x t) ((P.reframe R a b).y t) := by
      intro i
      change 0 < D.sep (a • R (P.x (b*t))) (a • R (P.y (b*t))) i
      rw [D.sep_scale R ha]
      exact mul_pos ha (H.regular (hi t h) i)
    refine ⟨Variational.safe_zero hr,map_accel R hd.dx a,map_accel R hd.dy a,?_,?_⟩
    · have hh := map_accel R hd.dv (a*b)
      rw [D.matrix_zero] at hh ⊢
      simp only [Path.reframe,D.force_scale R ha,Form.X]
      rw [← acceleration_scale R ha hlaw]
      exact hh
    have hh := map_accel R hd.dw (a*b)
    rw [D.matrix_zero] at hh ⊢
    simp only [Path.reframe,D.force_scale R ha,Form.Y]
    rw [← acceleration_scale R ha hlaw]
    exact hh
  intro t h
  rw [Path.det_scale]
  exact mul_pos (by positivity) (H.rank _ ⟨mul_pos hb h.1,
    (mul_le_mul_of_nonneg_left h.2 hb.le).trans_eq he⟩)

end Flight

end ThreeBody
