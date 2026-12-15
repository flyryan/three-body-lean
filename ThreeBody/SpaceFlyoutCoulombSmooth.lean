module

public import ThreeBody.SpaceFlyoutCoulombVariation

public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Regularity of the two-edge tidal field at equal arguments -/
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
abbrev Edges := E × E × E

def kernel (M : Masses) (z : Edges) := torque M z.1 z.2.1 z.2.2

lemma moment_diff : ContDiff ℝ 1 (fun p : E × E => moment p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [moment] <;> fun_prop

lemma kernel_diff (M : Masses) (x : E) (hw : 0 < ‖W‖) :
    ContDiffAt ℝ 1 (kernel M) (x,-W,-W) := by
  let x₀ : Edges := (x,-W,-W)
  have hl : ContDiffAt ℝ 1 (fun u : Edges => u.1) x₀ := by fun_prop
  have hm : ContDiffAt ℝ 1 (fun u : Edges => u.2.1) x₀ := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun u : Edges => u.2.2) x₀ := by fun_prop
  have he := neg_ne_zero.mpr (norm_pos_iff.mp hw)
  have hu := hm.norm ℝ he
  have hv := hn.norm ℝ he
  have hc : ContDiffAt ℝ 1 (fun u : Edges =>
      Average.secant ‖u.2.1‖ ‖u.2.2‖) x₀ := by
    unfold Average.secant
    exact (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)).div
      (((hu.add hv).mul (hu.pow 3)).mul (hv.pow 3)) (by
        simp only [x₀,norm_neg]
        positivity)
  exact ((contDiffAt_const.mul hc).mul ((hm.add hn).inner ℝ hl)).smul
    (moment_diff.contDiffAt.comp x₀ (hl.prodMk hm))

lemma radius_rate (hw : 0 < ‖W‖) (x : E) :
    HasDerivAt (fun s : ℝ => ‖W+s • x‖) (⟪W,x⟫/‖W‖) 0 := by
  have hr : HasDerivAt (fun s : ℝ => W+s • x) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add W
  have h := hr.norm_sq.sqrt (by simp only [zero_smul,add_zero]; positivity)
  simp only [sqrt_sq (norm_nonneg _),zero_smul,add_zero] at h
  convert! h using 1
  field_simp

end Tidal.LongRange

end ThreeBody.Space
