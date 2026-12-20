import FreeTangentBalance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Cross derivative in the zero-gravity charts. No symplectic hypothesis on the full scattering map. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


open Set

theorem constant {f : ℝ → ℝ} (a : ∀ r : J, ContinuousAt f (r:ℝ))
    (b : ∀ r : J, (r:ℝ)≠0 → HasDerivAt f 0 (r:ℝ)) :
    f (1/2)=f 0 := by
  have h : (0:ℝ)<1/2 := by norm_num
  have c : ContinuousOn f (Icc 0 (1/2)) := by
    intro x hx
    exact (a ⟨x,hx.1,hx.2.trans (by norm_num : (1/2:ℝ)≤1)⟩).continuousWithinAt
  have d : ∀ x∈ Ioo (0:ℝ) (1/2), HasDerivAt f 0 x := by
    intro x hx
    exact b ⟨x,hx.1.le,hx.2.le.trans (by norm_num : (1/2:ℝ)≤1)⟩ hx.1.ne'
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h c d
  norm_num at w
  linarith

theorem mixed (m : Data) (s : σ^2=1) (g : Clear p) (x : Point) (z : State) :
    omega m (fderiv ℝ (first m σ) p (x,0)) z =
      -pair m (fderiv ℝ (first m σ) p z).2 x := by
  rw [tangent_eq m s g,tangent_eq m s g,←add_eq_zero_iff_eq_neg]
  exact (constant (balance_cont m σ p x z) (balance_rate m s g x z)).trans
    (balance_zero m σ p x z)

def gap (m : Data) (p : State) := first m 1 p - first m (-1) p

theorem gap_at (m : Data) (g : Clear p) : AnalyticAt ℝ (gap m) p :=
  (first_at m (σ:=1) (by norm_num) g).sub (first_at m (σ:= -1) (by norm_num) g)

theorem gap_mixed (m : Data) (g : Clear p) (x : Point) (z : State) :
    omega m (fderiv ℝ (gap m) p (x,0)) z =
      -pair m (fderiv ℝ (gap m) p z).2 x := by
  have a : (1:ℝ)^2=1 := by norm_num
  have b : (-1:ℝ)^2=1 := by norm_num
  have d := ((first_at m a g).differentiableAt.hasFDerivAt.sub
    (first_at m b g).differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (gap m) p = _ at d
  rw [d,← test_apply]
  simp only [sub_apply,map_sub,test_apply,Prod.snd_sub,minus,
    mixed m a g,mixed m b g]
  ring

end
end Three.FreeTangent
