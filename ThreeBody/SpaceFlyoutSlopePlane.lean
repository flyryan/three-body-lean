module

public import ThreeBody.SpaceFlyoutSlopeSteer

/-! # Controlling planar energy and signed angular momentum simultaneously -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Layout

variable (A : Layout M)

def trim (j : ℝ) (z : ℂ) := A.steer (j-innerMass M*z.re) 0

lemma trim_bias (hj : A.Room j) (hz : A.zone ξ) : A.Bias (A.trim j ξ) := by
  apply A.steer_bias
  rw [abs_zero,add_zero]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (inner_pos M)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm ξ).trans hz) (inner_pos M).le) _).trans hj

lemma trim_cont (j : ℝ) : Continuous (A.trim j) := by
  unfold trim steer
  fun_prop

def in_plane (e j k : ℝ) := A.launch (A.speed e (A.trim j k) k) (A.trim j k) k

lemma in_plane_cont (e j : ℝ) : Continuous (A.in_plane e j) :=
  (A.launch_cont (A.speed_cont e (A.trim_cont j)) (A.trim_cont j)).comp
    Complex.continuous_ofReal

lemma plane_position : planar A.points := by
  unfold planar Ejection.Frame.send points place
  ext i <;> fin_cases i <;> simp [mirror,axis,base]

lemma plane_velocity (e j k : ℝ) : planar (A.in_plane e j k) := by
  unfold planar Ejection.Frame.send in_plane launch place
  ext i <;> fin_cases i <;> simp [mirror,axis,transverse,crossPlane,trim,steer,side,pole]

lemma trim_spin (e j k : ℝ) : total M A.points (A.in_plane e j k) = j • pole := by
  rw [in_plane,trim, A.total_eq]
  simp

lemma trim_dial (e j k : ℝ) : spin A.points (A.in_plane e j k) 2 = k :=
  congrArg Complex.re (A.across _ _ k)

lemma trial (e : ℝ) (hj : A.Room j) (g : Launch M A.points (A.in_plane e j))
    (hk : |k| < A.margin) : g.admissible (2*A.a) (A.b/2) k := by
  have hz : A.zone k := by rw [zone,Complex.norm_real,Real.norm_eq_abs]; exact hk.le
  exact ⟨A.pace _,A.cover (A.speed_min e (A.trim j k) k),
    A.departure (g.maximal k) (A.speed_min _ _ _) (A.trim_bias hj hz) hz⟩

theorem planar_shot (he : -(A.budget/2) ≤ e) (hj : A.Room j) :
    ∃ p k : ℝ, ∃ D f, Shot A p (A.trim j k) k D f ∧
      M.energyOf A.points (A.launch p (A.trim j k) k) = e ∧
      total M A.points (A.launch p (A.trim j k) k) = j • pole ∧
      planar (A.launch p (A.trim j k) k) := by
  obtain ⟨g⟩ := launch_exists M A.ordinary (A.in_plane_cont e j)
  have hh (u : ℝ) (hu : u ∈ Icc (-(A.margin/2)) (A.margin/2)) : |u| < A.margin :=
    (abs_le.mpr hu).trans_lt (_root_.half_lt_self A.hmargin)
  have ha (u : ℝ) (hu : u ∈ Icc (-(A.margin/2)) (A.margin/2)) :
      ∀ᶠ k in 𝓝 u, g.admissible (2*A.a) (A.b/2) k :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (hh u hu))).mono
      fun _ hk => A.trial e hj g hk
  obtain ⟨k,hk,hi⟩ := g.aim (_root_.half_pos A.hb) (by linarith only [A.hmargin])
    A.plane_position (fun u _ => A.plane_velocity _ _ u) ha
    (by rw [A.trim_dial]; exact neg_lt_neg A.affordable) (by rw [A.trim_dial]; exact A.affordable)
  have hz : A.zone k := by
    rw [zone,Complex.norm_real,Real.norm_eq_abs]
    exact (hh k (Ioo_subset_Icc_self hk)).le
  have hb := A.trim_bias hj hz
  refine ⟨A.speed e (A.trim j k) k,k,g.live k,g.orbitAt k,?_,A.prescribed he hb hz,
    A.trim_spin e j k,A.plane_velocity e j k⟩
  exact ⟨g.maximal k,A.speed_min _ _ _,hb,hz,0,hi,by apply Complex.ext <;> simp [Bundle.dial]⟩

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
