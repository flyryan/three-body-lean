module

public import ThreeBody.SpaceFlyoutCoulombEdges

/-! # Second tidal term, also at regularized binary contacts -/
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
lemma comparison (hw : 0 < ‖W‖) (hx : Repeats f X) (hh : Matched f X)
    (hB : Offset M f W B) :
    Tendsto (fun t => epoch M W t •
      (kernel M (triple M W f t)-leading M W (X t)) - tilted M W B (X t))
      atTop (𝓝 0) := by
  obtain ⟨T,hT,hp⟩ := hx.periodic
  apply along (hp.compact_of_continuous hT.ne' hx.continuous)
  intro l hl x hX
  have hm : Tendsto (model W X) l (𝓝 (x,-W,-W)) := hX.prodMk_nhds tendsto_const_nhds
  have hv := first_variation (kernel_diff M x hw) (kernel_rate M B x hw)
    (state_limit hl hX hx hh hB) hm (drift hl hX hx hh hB)
  have ht := hv.sub ((tilted_cont M W B).continuousAt.tendsto.comp hX)
  simpa only [model,kernel,Average.diagonal M _ hw,sub_self,Function.comp_def] using ht

theorem expansion (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hh : Matched f X) (hw : 0 < ‖W‖) (hB : Offset M f W B) :
    Tendsto (fun t => epoch M W t •
      ((epoch M W t)^3 • deriv (BoundedPair.turn f) t-leading M W (X t))-tilted M W B (X t))
      atTop (𝓝 0) := by
  apply (comparison hw hx hh hB).congr'
  filter_upwards [Average.apart h,(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))]
    with t ht hu
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht.2
  simp only [kernel,triple,Average.scaled M _ hu h₁ h₂,
    (BoundedPair.turn_rate H ht.1 ht.2).deriv,Average.measured M ht.2]

theorem two_terms (H : MaximalFlight M Q V D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    ∃ B, Offset M f W B ∧ Tendsto (fun t => epoch M W t •
      ((epoch M W t)^3 • deriv (BoundedPair.turn f) t-leading M W (X t))-tilted M W B (X t))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,_⟩ := offset H.flight h hx hw hW
  exact ⟨B,hB,expansion H.flight h hx (matching H h hx) hw hB⟩

end Tidal.LongRange

end ThreeBody.Space
