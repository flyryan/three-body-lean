module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownLevels

/-! # Restoring the seventeenth coefficient by changing the velocity plane -/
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

namespace Frame

/-- Both velocity choices are physically possible at the given masses and scale.
The opposite inner energy leaves all parameters of the scale unchanged. -/
structure Fits (M : Masses) (d₀ : Frame) : Prop where
  valid : d₀.Valid
  first : Lift.Possible (d₀.atSign 1)
  other : Lift.Possible (d₀.atSign (-1))
  scale : ∃ R ℓ : ℝ, Lift.ScaleFor (d₀.atSign 1) M R ℓ

variable {d₀ : Frame}

theorem Fits.second (h : Fits M d₀) :
    ∃ R ℓ : ℝ, Lift.ScaleFor (d₀.atSign 1) M R ℓ ∧
      Lift.ScaleFor (d₀.atSign (-1)) M R ℓ := by
  obtain ⟨R,ℓ,q⟩ := h.scale
  exact ⟨R,ℓ,q,q.far,q.close,q.weight,q.cusp,q.full,q.single,q.cube,q.shift,q.mix⟩

lemma Fits.normal (h : Fits M d₀) : Fits M d₀.normal := by
  obtain ⟨R,ℓ,q⟩ := h.scale
  refine ⟨normal_valid h.valid,?_,?_,R,ℓ,?_⟩
  · rw [normal_data h.valid]
    exact normal_possible h.first d₀.increment_nonneg
  · rw [normal_data h.valid]
    exact normal_possible h.other d₀.increment_nonneg
  rw [normal_data h.valid]
  exact normal_scale q d₀.increment

lemma Levels.normal (h : d₀.Levels n) : d₀.normal.Levels 17 := by
  refine ⟨h.r12,h.r14,?_,d₀.normal_sixteen.trans h.r16,?_,by omega,by omega⟩
  · simp [eq15,Frame.normal]
  intro _
  simp [eq17,Frame.normal]

lemma Levels.lower (h : d₀.Levels n) {k : ℕ} (hk : k≤n) : d₀.Levels k :=
  ⟨h.r12,h.r14,h.r15,h.r16,fun hn => h.r17 (hn.trans hk),
    fun hn => h.r18 (hn.trans hk),fun hn => h.r19 (hn.trans hk)⟩

lemma Levels.stopped (h : d₀.Levels 18) (hp : d₀.p=0) (hq : d₀.q=0) :
    d₀.Levels 19 := by
  refine ⟨h.r12,h.r14,h.r15,h.r16,fun _ => h.r17 (by decide),fun _ => h.r18 le_rfl,?_⟩
  intro _
  simp [eq19,hp,hq]

lemma Levels.quiet (h : d₀.Levels 19) (j : d₀.Valid) :
    d₀.p=0 ∧ d₀.q=0 := by
  have he := level_sufficient j h le_rfl
  exact still j (he 12 (by decide)) (he 14 (by decide)) (he 15 (by decide))
    (he 16 (by decide)) (he 17 (by decide)) (he 18 (by decide)) (he 19 le_rfl)

end Frame

/-- Feasibility of a single sign ambiguity at the chosen pair, with
no quantification over orbits or observation times. -/
def Admits (M : Masses) (n : ℕ) : Prop :=
  ∃ d₀ : Frame, d₀.Fits M ∧ d₀.Levels n

theorem admits_seventeen (M : Masses) : Admits M 16 ↔ Admits M 17 := by
  constructor
  · rintro ⟨d₀,h,k⟩
    exact ⟨d₀.normal,h.normal,k.normal⟩
  rintro ⟨d₀,h,k⟩
  exact ⟨d₀,h,k.lower (by decide)⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
