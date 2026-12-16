module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownOrbit

/-! # Removing the two velocity projections without changing the sixteenth test -/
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

/-- Keep the two contact directions, set the two measured velocity
projections to zero, and give the spectator the indicated additional
squared speed. -/
def normalData (i : Data) (r : ℝ) : Data := {i with p:=0,y:=0,V:=i.V+r}

lemma normal_possible {i : Data} (h : Lift.Possible i) {r : ℝ} (hr : 0≤r) :
    Lift.Possible (normalData i r) := by
  have hv := add_nonneg ((sq_nonneg i.p).trans h.speed) hr
  refine ⟨h.size,h.cusp,h.single,h.apart,h.balance,h.gravity,h.cosine,?_,?_⟩
  · change (0:ℝ)^2 ≤ i.V+r
    simpa using hv
  simp only [normalData,zero_mul,sub_zero,zero_pow (by decide : 2≠0)]
  exact mul_nonneg (sub_nonneg.mpr h.cosine) hv

lemma normal_scale {i : Data} {R : ℝ} (h : Lift.ScaleFor i M R ℓ) (r : ℝ) :
    Lift.ScaleFor (normalData i r) M R ℓ :=
  ⟨h.far,h.close,h.weight,h.cusp,h.full,h.single,h.cube,h.shift,h.mix⟩

lemma normal_energy (i : Data) (r : ℝ) :
    Lift.energy (normalData i r)=Lift.energy i+i.I*r/2 := by
  simp only [Lift.energy,normalData]
  ring

namespace Frame

def increment (d₀ : Frame) := d₀.p^2/2+2*d₀.q^2/5

def normal (d₀ : Frame) : Frame :=
  {d₀ with p:=0,q:=0,L:=d₀.L+d₀.tau*d₀.increment}

lemma increment_nonneg (d₀ : Frame) : 0≤d₀.increment := by unfold increment; positivity

variable {d₀ : Frame}

lemma normal_valid (h : d₀.Valid) : d₀.normal.Valid :=
  ⟨h.size,h.plus,h.mix,h.body,h.total,
    add_nonneg h.motion (mul_nonneg h.tpos.le d₀.increment_nonneg),h.angle,h.bound,h.gravity⟩

lemma normal_data (h : d₀.Valid) (s : ℝ) :
    d₀.normal.atSign s = normalData (d₀.atSign s) d₀.increment := by
  have ht := h.tpos.ne'
  have he : (d₀.L+d₀.tau*d₀.increment)/d₀.tau=d₀.L/d₀.tau+d₀.increment := by
    rw [add_div,mul_div_cancel_left₀ _ ht]
  simp only [normalData,atSign,normal,tau,cusp,mixing,singleMass,skew,whole,mul_zero,
    zero_mul,add_zero]
  unfold tau at he
  rw [he]
  congr 1
  ring

lemma normal_sixteen (d₀ : Frame) : d₀.normal.eq16 = d₀.eq16 := by
  simp only [eq16,normal,increment,sqU,sqV,tau]
  ring

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
