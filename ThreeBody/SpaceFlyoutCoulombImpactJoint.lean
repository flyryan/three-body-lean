module

public import ThreeBody.SpaceFlyoutCoulombImpactMeasured

/-! # Matching an unbounded sequence of impact observations with no assumed labels -/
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

variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

/-- The two observation times may be tied by any relation R, for example
equality. No cadence or equality away from the reported readings is assumed. -/
def Often (M N : Masses) (f g : ℝ → Triple3) (I : Set ℝ) (R : ℝ → ℝ → Prop) :=
  ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧ lengthAt f z.1=0 ∧ z.2 ∈ I ∧
    Matches (inertiaAt M f) z.1 (inertiaAt N g) z.2

/-- Same observations, now with the physical pair matched. -/
def Joint (M N : Masses) (f g : ℝ → Triple3) (I : Set ℝ) (R : ℝ → ℝ → Prop) :=
  ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧ lengthAt f z.1=0 ∧ z.2 ∈ I ∧
    Matches (inertiaAt M f) z.1 (inertiaAt N g) z.2 ∧ lengthAt g z.2=0

lemma first_time : Tendsto (fun z : ℝ × ℝ => z.1) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a,a)] with z hz
  exact hz.1

lemma second_time : Tendsto (fun z : ℝ × ℝ => z.2) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a,a)] with z hz
  exact hz.2

lemma Often.contacts (h : Often M N f f' D' R) : Contacts f :=
  first_time.frequently (h.mono fun _ hz => hz.2.1)

lemma Joint.left (h : Joint M N f f' D' R) : Contacts f :=
  first_time.frequently (h.mono fun _ hz => hz.2.1)

lemma Joint.right (h : Joint M N f f' D' R) : Contacts f' :=
  second_time.frequently (h.mono fun _ hz => hz.2.2.2.2)

lemma Often.cycle (h : Often M N f f' D' R)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) :
    Joint M N f f' D' R ∨ Joint M (masses N) f (rot f') D' R ∨
      Joint M (masses (masses N)) f (rot (rot f')) D' R := by
  unfold Joint
  rw [←frequently_or_distrib,←frequently_or_distrib]
  apply (h.and_eventually (first_time.eventually (Average.apart ho))).mono
  rintro z ⟨⟨hr,hs,ht,hw⟩,hu⟩
  rcases (labels_split f' z.2).mp (packet_hit H H' hu.1 ht hs hw) with hz|hz|hz
  · exact Or.inl ⟨hr,hs,ht,hw,hz⟩
  · exact Or.inr (Or.inl ⟨hr,hs,ht,hw.cycle,hz⟩)
  exact Or.inr (Or.inr ⟨hr,hs,ht,hw.cycle.cycle,hz⟩)

lemma Often.record (H : MaximalFlight M Q V D f) (ho : Outcome D f)
    (hc : Contacts f) (ht : ∀ᶠ t in atTop, t∈D')
    (he : inertiaAt M f =ᶠ[atTop] inertiaAt N f') :
    Often M N f f' D' Eq := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  apply frequently_atTop.mpr
  intro z
  obtain ⟨t,hz,hu,hv,hw,hx⟩ := (hc.and_eventually
    ((Average.apart ho).and (ht.and ((eventually_gt_atTop T).and
      (eventually_ge_atTop (max z.1 z.2)))))).exists
  refine ⟨(t,t),⟨(le_max_left _ _).trans hx,(le_max_right _ _).trans hx⟩,rfl,hz,hv,
    same_packet H hu.1 hz ?_⟩
  filter_upwards [lt_mem_nhds hw] with t' ht'
  exact hT _ (le_of_lt ht')

end Impact

end Tidal.LongRange

end ThreeBody.Space
