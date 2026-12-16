module

public import ThreeBody.SpaceFlyoutCoulombImpactPeak

/-! # Seven observables at a collision and their transfer laws -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}


theorem surplus_late (H : MaximalFlight M Q V D f) (ho : Outcome D f) (L : ℝ) :
    ∀ᶠ t in atTop, lengthAt f t = 0 →
      Surplus (inertiaAt M f) t (M.energyOf Q V) L := by
  obtain ⟨j⟩ := channel H.flight ho.1
  have hneg := j.bounded_iff.mp ho
  have hw := j.hc.trans_le (j.drift hneg.le)
  have hg : 0 < outerMass M*‖j.W‖^2-2*M.energyOf Q V := by
    have h : M.energyOf Q V-outerMass M*(‖j.W‖^2/2) < 0 :=
      by simpa only [zero_mul] using (div_lt_iff₀ (inner_pos M)).mp hneg
    linarith only [h]
  have hs := radial_asymptote j hw
  have hx : Tendsto (fun t => √(inertiaAt M f t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (large_reading H ho)
  have h := (hs.pow 2).const_mul (outerMass M)
  have hi := h.pos_mul_atTop (mul_pos (outer_pos M) (sq_pos_of_pos hw)) hx
  have hk := (h.sub_const (2*M.energyOf Q V)).pos_mul_atTop hg hx
  filter_upwards [j.late,hs.eventually (lt_mem_nhds hw),hi.eventually (eventually_gt_atTop L),
    hk.eventually (eventually_gt_atTop L)] with t ht hv he hf
  intro hz
  have k := Site.mk H.flight (j.future ht) hz
  refine ⟨?_,by rwa [k.normal],by rwa [k.normal]⟩
  rw [←dilationAt,k.dilation]
  exact mul_pos (mul_pos (outer_pos M) hv) k.radius_pos

/-- The seven entries are inertia, half its time derivative and five
normalized finite limits involving half its second derivative. -/
structure Imprint where
  size : ℝ
  expansion : ℝ
  residue : ℝ
  finite : ℝ
  even : ℝ
  odd : ℝ
  stretch : ℝ

def Imprint.read (z : Imprint) (p : ℝ → ℝ) (t : ℝ) : Prop :=
  z.size=p t ∧ z.expansion=deriv p t/2 ∧
    Refined t z.residue z.finite z.even z.odd z.stretch (sensor p)

/-- Agreement at two possibly different observation times. -/
def Matches (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) :=
  ∃ z : Imprint, z.read p s ∧ z.read q t

theorem Imprint.unique {z w : Imprint} (h : z.read p t) (k : w.read p t) : z=w := by
  obtain ⟨hs,ht,hg,hv,hw⟩ := h.2.2.unique k.2.2
  have hx := h.1.trans k.1.symm
  have hy := h.2.1.trans k.2.1.symm
  cases z; cases w
  congr

lemma Imprint.transport {z : Imprint} (h : z.read p t) (he : p =ᶠ[𝓝 t] q) :
    z.read q t := by
  refine ⟨h.1.trans he.eq_of_nhds,?_,
    h.2.2.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds)⟩
  rw [←he.deriv.eq_of_nhds,h.2.1]

lemma Fingerprint.read (j : Fingerprint p τ M e h ι a) :
    ∃! z : Imprint, z.read p τ := by
  refine ⟨⟨_,_,_,_,_,_,_⟩,⟨rfl,rfl,j.trace⟩,?_⟩
  exact fun _ hu => Imprint.unique hu ⟨rfl,rfl,j.trace⟩

lemma Matches.germ (he : p =ᶠ[𝓝 τ] q) (j : Fingerprint p τ M e h ι a) :
    Matches p τ q τ := by
  obtain ⟨z,hz,_⟩ := j.read
  exact ⟨z,hz,Imprint.transport hz he⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
