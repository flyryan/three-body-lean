module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownAsymmetric
public import ThreeBody.SpatialSignalJets

/-! # Reflection of the size trace on the overlap -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

lemma even_near (ha : AnalyticAt ℝ (chart p s) 0) (he : EvenRows p s) :
    p =ᶠ[𝓝 s] (fun t => p (2*s-t)) := by
  have h₀ : AnalyticAt ℝ (fun u : ℝ => -u) 0 := analyticAt_id.neg
  have h₁ : AnalyticAt ℝ (fun u : ℝ => chart p s (-u)) 0 :=
    AnalyticAt.fun_comp (g:=chart p s) (by simpa using ha) h₀
  have smooth {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) : Signal.SmoothAt q 0 := by
    intro n
    have hh : AnalyticAt ℝ (iteratedDeriv n q) 0 := by
      induction n with
      | zero => simpa using hq
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact hh.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have branched {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) : Signal.Branched q 0 :=
    ⟨1,one_ne_zero,by simp,by simpa using hq⟩
  have h₂ := Signal.from_jet (branched ha) (branched h₁) (smooth ha) (smooth h₁) (by
    intro m
    rw [iteratedDeriv_comp_neg,neg_zero]
    rcases Nat.even_or_odd m with hm|hm
    · rw [hm.neg_pow,one_pow,one_smul]
    have hz := he m (Nat.odd_iff.mp hm)
    have hh := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    rw [hh,smul_zero])
  change ∀ᶠ t in 𝓝 s, p t=p (2*s-t)
  rw [←cube_map s,Filter.eventually_map]
  filter_upwards [h₂] with t ht
  change chart p s t=chart p s (-t) at ht
  unfold chart at ht
  rwa [show 2*s-(s+t^3)=s+(-t)^3 by ring]

lemma mirror_branch (H : MaximalFlight M Q V D f)
    (ht : 2*s-t∈D) : Signal.Branched (fun u => inertiaAt M f (2*s-u)) t := by
  refine ⟨3,by decide,by simpa using cube_map 0,?_⟩
  have h₀ : AnalyticAt ℝ (fun u : ℝ => -u) 0 := analyticAt_id.neg
  have h₁ : AnalyticAt ℝ (chart (inertiaAt M f) (2*s-t)) (-0) := by
    rw [neg_zero]
    exact analytic_chart H (regular_launch H) ht
  convert h₁.fun_comp h₀ using 1
  ext u
  simp only [chart]
  congr 1
  ring

/-- Equality at all shared dates of the original and reflected records. -/
theorem even_overlap (H : MaximalFlight M Q V D f) (hs : s∈D)
    (he : EvenRows (inertiaAt M f) s) (ht : t∈D) (hr : 2*s-t∈D) :
    inertiaAt M f t=inertiaAt M f (2*s-t) := by
  let A := {u : ℝ | 2*s-u∈D}
  have hA : A.OrdConnected := by
    refine ⟨?_⟩
    intro x hx y hy z hz
    exact H.flight.interval.Icc_subset (show 2*s-y∈D from hy) hx
      ⟨sub_le_sub_left hz.2 _,sub_le_sub_left hz.1 _⟩
  have hi := (H.flight.interval.ordConnected.inter hA).isPreconnected
  have h₀ : s∈D ∩ A := ⟨hs,by change 2*s-s∈D; rwa [show 2*s-s=s by ring]⟩
  have h₁ := Signal.Branched.propagate hi
    (fun _ hu => Signal.local_record H (regular_launch H) hu.1)
    (fun _ hu => mirror_branch H (s:=s) hu.2)
    h₀ (even_near (analytic_chart H (regular_launch H) hs) he)
  exact (h₁ t ⟨ht,hr⟩).self_of_nhds

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
