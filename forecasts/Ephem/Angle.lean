module

public import Ephem.Arc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

structure ClockPath (M:Masses) (f:ℝ→Triple3) (T t:ℝ) (θ:ℝ→ℝ): Prop where
  start : θ T = 0
  rate : ∀ s∈Icc T t,HasDerivAt θ (angularRate M f s) s

lemma lift (a:B.Arc f T t): ∃ θ,ClockPath M f T t θ:=by
  let σ (r:ℝ):=max T (min r t)
  have hb (r:ℝ) : σ r∈Icc T t:=
    ⟨le_max_left _ _,max_le a.time (min_le_right _ _)⟩
  have hc:Continuous (angularRate M f ∘ σ):=by
    apply continuous_iff_continuousAt.2
    intro r
    have k:=a.restrict (hb r)
    have d:ContinuousAt (angularRate M f) (σ r):=by
      obtain ⟨h₁,h₂⟩:=motion k
      have p:=(state k).pos
      exact (scale_rate (state k) h₁ h₂).continuousAt.div h₁.continuousAt.norm p.ne'
    exact d.comp (continuousAt_const.max (continuousAt_id.min continuousAt_const))
  refine ⟨fun x=>∫ u in T..x,(angularRate M f ∘ σ) u,by simp,?_⟩
  intro s h
  have hd:=intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable T s)
    (hc.stronglyMeasurableAtFilter _ _) (hc.continuousAt (x:=s))
  rw [Function.comp_apply,show σ s=s by simp [σ,min_eq_left h.2,max_eq_right h.1]] at hd
  exact hd

lemma components (a:B.Arc f T t):
    HasDerivAt (firstLift M f)
      (angularRate M f t*secondLift M f t+perturb driftQ M f t) t ∧
    HasDerivAt (secondLift M f)
      (-angularRate M f t*firstLift M f t+perturb driftD M f t) t:=by
  obtain ⟨p,q⟩:=motion a
  have k:=eccS_rate (state a) p q
  rw [eccS_identity (state a)] at k
  exact ⟨k,eccC_rate (state a) p q⟩

variable {θ:ℝ→ℝ}
lemma rotated (a:B.Arc f T t) (h:ClockPath M f T t θ) (hs:s∈Icc T t) :
    HasDerivAt (fun r=>turn (firstLift M f r) (secondLift M f r) (θ t-θ r))
      (turn (perturb driftQ M f s) (perturb driftD M f s) (θ t-θ s)) s ∧
    HasDerivAt (fun r=>side (firstLift M f r) (secondLift M f r) (θ t-θ r))
      (side (perturb driftQ M f s) (perturb driftD M f s) (θ t-θ s)) s:=by
  obtain ⟨p,q⟩:=components (a.restrict hs)
  have d:=(h.rate s hs).const_sub (θ t)
  constructor
  · convert! (d.cos.mul p).add (d.sin.mul q) using 1
    simp only [Scattering.turn,smul_eq_mul]
    ring
  · convert! (d.sin.neg.mul p).add (d.cos.mul q) using 1
    simp only [Scattering.side,smul_eq_mul,Pi.neg_apply]
    ring

lemma mean_slope (a:B.Arc f T t) (h:ClockPath M f T t θ) (hs:s∈Icc T t) (n:ℝ):
    HasDerivAt (fun r=>θ r-firstLift M f r-n*(r-T))
      (Scattering.clock M f s - n - perturb driftQ M f s) s:=by
  obtain ⟨p,q⟩:=motion (a.restrict hs)
  have k:=eccS_rate (state (a.restrict hs)) p q
  convert! ((h.rate s hs).sub k).sub (((hasDerivAt_id' s).sub_const T).const_mul n) using 1
  unfold Scattering.clock angularRate perturb
  ring

end Ephem
