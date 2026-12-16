module

public import ThreeBody.SpaceFlyoutCoulombImpactLate
public import ThreeBody.SpaceFlyoutCoulombImpactExample

/-! # A single late collision replaces three observations for a recurring escaping pair -/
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
/-- No hypothesis about future behavior on the competing trajectory. -/
theorem single_mass (h : Single p τ (signature M) e a (√(marker M)) ι) (hd : Echo.Dominant M)
    (H : MaximalFlight N Q V D f) (ht : τ ∈ D) (hp : p =ᶠ[𝓝 τ] inertiaAt N f)
    (hg : N.G=M.G) (hm : N.total=M.total) :
    N.energyOf Q V=e ∧ spinSquare N Q V=ι ∧ Excluded N f τ M.m₁ ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K := by
  obtain ⟨he,hj,b,hk,ha⟩ := single h H ht hp
  obtain ⟨K,hK,rfl,hc⟩ := slots hg hm hk
  have hpair := hc.dominant hd
  exact ⟨he.symm,hj.symm,hpair.1.symm ▸ ha,K,hK,hpair⟩

/-- Contact at a fixed time can be specified solely by one positive residue. -/
theorem single_iff (H : MaximalFlight M Q V D f) (ho : Outcome D f) :
    ∀ᶠ t in atTop, ∀ η e h ω ι,
      Single (inertiaAt M f) t η e h ω ι ↔
        lengthAt f t=0 ∧ η=signature M ∧ e=M.energyOf Q V ∧
        h=internal M (M.energyOf Q V) f t ∧ ω=√(marker M) ∧ ι=spinSquare M Q V := by
  obtain ⟨T,c,hc,hD,hc'⟩ := ho.1
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ),late H ho]
    with t ht hpos hl
  intro η e h ω ι
  constructor
  · intro j
    obtain ⟨he,hj,_,_,ha⟩ := single j H (hD ht) EventuallyEq.rfl
    have hsep := (mul_pos hc hpos).trans_le (hc' t ht)
    have hz : lengthAt f t=0 := by
      obtain ⟨hb,hc''⟩ := lt_min_iff.mp hsep
      rcases ha with ⟨h₀,_⟩|⟨h₀,_⟩|⟨h₀,_⟩
      · exact collision_gap h₀
      · exact False.elim (hc''.ne' (by rw [h₀,sub_self,norm_zero]))
      exact False.elim (hb.ne' (by rw [h₀,sub_self,norm_zero]))
    have k := (hl hz).1
    have hw := j.1.exterior_eq k j.2.1
    obtain ⟨hη,_,hb⟩ := j.1.magnitude k
    rw [he,hw] at hb
    exact ⟨hz,hη,he,by linarith only [hb],hw,hj⟩
  rintro ⟨hz,rfl,rfl,rfl,rfl,rfl⟩
  exact hl hz

open Endpoint.LimitCase

def OneTest (p : ℝ → ℝ) (t : ℝ) :=
  ∀ {N : Masses} {Q V : Triple3} {D : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N Q V D g → t ∈ D → p =ᶠ[𝓝 t] inertiaAt N g →
      N.energyOf Q V= -(35/176) ∧ spinSquare N Q V=0 ∧
      (N.G=245/968 → N.total=3 → N.m₁=1 ∧ N.m₂=1 ∧ N.m₃=1)

/-- Concrete nonvacuous arbitrarily late single observations. -/
theorem example_one :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      ∃ᶠ t in atTop, t∈D ∧ (f t).2.1=(f t).2.2 ∧ OneTest (inertiaAt system f) t := by
  obtain ⟨D,f,H,ho,hc,_⟩ := Echo.exact_contact
  have hd : Echo.Dominant system := by
    rw [Echo.Dominant,Echo.mass_combo]
    norm_num [system]
  obtain ⟨T,_,_,hD,_⟩ := ho.1
  refine ⟨D,f,H,ho,hc,?_⟩
  apply ((show ∃ᶠ t in atTop, lengthAt f t=0 from hc).and_eventually
    ((eventually_ge_atTop T).and (late H ho))).mono
  rintro t ⟨hz,ht,hl⟩
  have j := Site.mk H.flight (hD ht) hz
  refine ⟨j.here,j.same,?_⟩
  intro N Q V D' g H' hg hp
  obtain ⟨he,hi,b,hk,_⟩ := single (hl hz) H' hg hp
  rw [Endpoint.LimitCase.energy] at he
  rw [straight] at hi
  refine ⟨he.symm,hi.symm,fun hG hM => ?_⟩
  obtain ⟨K,hK,_,hcomp⟩ := slots hG (show N.total=system.total by
    rw [hM]; norm_num [system,Masses.total]) hk
  exact fixed_example hK (hcomp.dominant hd)

end Impact

end Tidal.LongRange

end ThreeBody.Space
