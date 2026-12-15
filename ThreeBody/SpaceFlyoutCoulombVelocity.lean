module

public import ThreeBody.SpaceFlyoutCoulombIntegrate

/-! # Universal first correction to the relative velocity of the escaping body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
def shift (M : Masses) (W : E) := M.G*M.total/‖W‖^3

lemma pull_diff (hx : x ≠ 0) : DifferentiableAt ℝ pull x := by
  have hh := differentiableAt_id (𝕜:=ℝ) (x:=x)
  exact (((hh.norm ℝ hx).pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul hh

lemma pull_scale (x : E) (ht : 0 < t) : pull (t⁻¹ • x) = t^2 • pull x := by
  rw [pull,pull,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,smul_smul,smul_smul]
  congr 1
  rw [mul_pow,inv_pow,mul_inv,inv_inv]
  ring_nf
  field_simp

def wing (f : ℝ → Triple3) (t : ℝ) : E := t⁻¹ • ((f t).2.1-(f t).1)
def tip (f : ℝ → Triple3) (t : ℝ) : E := t⁻¹ • ((f t).2.2-(f t).1)

lemma field (M : Masses) (f : ℝ → Triple3) (ht : 0 < t) :
    t^2 • force M f t =
      (M.G*M.total) • (Flyout.left M • pull (wing f t)+Flyout.right M • pull (tip f t)) := by
  rw [force,Flyout.offset_accel,wing,tip,pull_scale _ ht,pull_scale _ ht]
  module

lemma base (M : Masses) (W : E) :
    (M.G*M.total) • (Flyout.left M • pull (-W)+Flyout.right M • pull (-W)) =
      -(shift M W • W) := by
  rw [←add_smul,Flyout.split,one_smul,pull,norm_neg,smul_neg,smul_neg,smul_smul,
    shift,div_eq_mul_inv]

lemma acceleration (M : Masses) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) :
    Tendsto (fun t => t^2 • force M f t) atTop (𝓝 (-(shift M W • W))) := by
  obtain ⟨hv,hu⟩ := Average.scaled_vectors hx hW
  have hh := (pull_diff (neg_ne_zero.mpr (norm_pos_iff.mp hw))).continuousAt
  rw [←base M W]
  apply ((((hh.tendsto.comp hv).const_smul (Flyout.left M)).add
    ((hh.tendsto.comp hu).const_smul (Flyout.right M))).const_smul (M.G*M.total)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (field M f ht).symm

lemma motion (H : Flight M e D f) (h : Outcome D f) :
    ∀ᶠ t in atTop, HasDerivAt (jacobi M f) (deriv (jacobi M f) t) t ∧
      HasDerivAt (deriv (jacobi M f)) (force M f t) t :=
  (Average.apart h).mono fun _ ht =>
    ⟨(Ejection.spectator_diff (H.laws _ ht.1) ht.2).hasDerivAt,
      Ejection.spectator_law H ht.1 ht.2⟩

theorem velocity (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    Tendsto (fun t => t • (deriv (jacobi M f) t-W)) atTop (𝓝 (shift M W • W)) := by
  have hd := motion H h
  have hy := acceleration M hx hw (RadialPhase.limiting_ray (hd.mono fun _ ht => ht.1) hW)
  have ht := tail (n:=1) one_pos hW (hd.mono fun _ ht => ht.2) hy
  simpa using ht

end Tidal.LongRange

end ThreeBody.Space
