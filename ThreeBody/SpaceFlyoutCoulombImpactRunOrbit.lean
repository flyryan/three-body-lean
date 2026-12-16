module

public import ThreeBody.SpaceFlyoutCoulombImpactRunDepart

/-! # A complete flight with two distinguishable collisions -/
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
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
lemma straight : spinSquare body start (kick 1)=0 := by
  have hz : total body start (kick 1)=0 := by
    ext i
    fin_cases i <;> norm_num [total,Flyout.offset,spin,pair,start,kick,moment,pt]
  rw [spinSquare,hz,norm_zero]
  norm_num

theorem complete (H : MaximalFlight body start (kick 1) D f) :
    D=univ ∧ ∃ t ∈ Ico (-(1:ℝ)/50) 0, Excluded body f t 1 ∧ inertiaAt body f t ≤ 360/41 := by
  obtain ⟨D',g,H'⟩ := spatial body start (kick (-1)) ordinary
  have hm : MaximalFlight body start (-(kick 1)) D' g := kick_flip ▸ H'
  constructor
  · apply eq_univ_of_forall
    intro s
    rcases le_total 0 s with hs|hs
    · exact (forward (Or.inl rfl) H).full hs
    · have ht : -s ∈ D' := (forward (Or.inr rfl) H').full (neg_nonneg.mpr hs)
      simpa only [neg_neg] using (Burrau.flip_future ordinary H hm ht).1
  obtain ⟨t,ht,hD,ha,hb⟩ := backward_hit H'
  have he := (Burrau.flip_future ordinary H hm hD).2
  refine ⟨-t,⟨by linarith only [ht.2],neg_neg_of_pos ht.1⟩,
    Or.inr (Or.inr ⟨by rw [he,ha],rfl⟩),?_⟩
  rw [inertiaAt,he]
  exact hb

def Reads (p : ℝ → ℝ) (s t : ℝ) : Prop :=
  ∀ {N : Masses} {Q V : Triple3} {D : Set ℝ} {g : ℝ → Triple3},
  MaximalFlight N Q V D g → N.G=1 → s∈D → t∈D →
  p =ᶠ[𝓝 s] inertiaAt N g → p =ᶠ[𝓝 t] inertiaAt N g →
    Ordered N 32 1 8 ∧ Excluded N g s 32 ∧ Excluded N g t 1 ∧
      N.energyOf Q V=1320000/41-440/3 ∧ spinSquare N Q V=0

theorem solve (H : MaximalFlight body start (kick 1) univ f) :
    ∃ s ∈ Ioc (0:ℝ) (1/100), ∃ t ∈ Ico (-(1:ℝ)/50) 0,
      Excluded body f s 32 ∧ Excluded body f t 1 ∧
      1320/41 < inertiaAt body f s ∧ inertiaAt body f t ≤ 360/41 ∧
      0 < deriv (inertiaAt body f) s ∧ Reads (inertiaAt body f) s t := by
  obtain ⟨s,hs,hs',ha,hi,hd⟩ := forward_hit H
  obtain ⟨_,t,ht,hb,hk⟩ := complete H
  refine ⟨s,hs,t,ht,ha,hb,hi,hk,hd,?_⟩
  intro N Q V D g H' hg hs'' ht'' h₁ h₂
  obtain ⟨⟨c,⟨hc,_⟩,hc'⟩,hh⟩ := two_masses H H' hs' (mem_univ t) hs'' ht''
    h₁ h₂ ha hb (by norm_num) hd.ne' hg.symm
  have hv : c=8 := by
    have hsum := hc.total
    norm_num [body,Masses.total] at hsum
    linarith only [hsum]
  subst c
  obtain ⟨he,hj⟩ := hh (by linarith only [hi,hk])
  rw [enr (Or.inl rfl)] at he
  rw [straight] at hj
  exact ⟨hc'.1,hc'.2.1,hc'.2.2,he.symm,hj.symm⟩

/-- The exact release and inverse guarantee; no runtime witness. -/
theorem mixed_example :
    ∃ f, MaximalFlight body start (kick 1) univ f ∧
      ∃ s ∈ Ioc (0:ℝ) (1/100), ∃ t ∈ Ico (-(1:ℝ)/50) 0,
        Excluded body f s 32 ∧ Excluded body f t 1 ∧
        1320/41 < inertiaAt body f s ∧ inertiaAt body f t ≤ 360/41 ∧
        0 < deriv (inertiaAt body f) s ∧ Reads (inertiaAt body f) s t := by
  obtain ⟨D,f,H⟩ := spatial body start (kick 1) ordinary
  obtain rfl := (complete H).1
  exact ⟨f,H,solve H⟩

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
