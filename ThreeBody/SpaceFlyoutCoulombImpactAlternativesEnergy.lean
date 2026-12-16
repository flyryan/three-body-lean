module

public import ThreeBody.SpatialLiftDescribes
public import ThreeBody.SpatialEverySixteen

/-! # The two possible energies at fixed masses and gravity -/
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
open ContactSeries
open Inertia (marker)
namespace Alternatives

/-- Force scale at a BC encounter as a function of the observed size. -/
def forceAt (M : Masses) (I : ℝ) := Real.sqrt (marker M / I^3)

/-- Twice the mean of the two possible centered energies. -/
def sumAt (M : Masses) (p : ℝ → ℝ) (t : ℝ) :=
  term (chart p t) 6-p t*forceAt M (p t)

/-- Numerical equation for the energy. The coefficients use only the
instantaneous size and the terms of orders four, six and eight. -/
def Compatible (M : Masses) (p : ℝ → ℝ) (t e : ℝ) : Prop :=
  81*(2*e-sumAt M p t)^2=28*term (chart p t) 4*term (chart p t) 8

theorem Compatible.either {E : ℝ} (h : Compatible M p t E)
    (k : Compatible M p t e) : e=E ∨ e=sumAt M p t-E := by
  have hh := mul_left_cancel₀ (show (81:ℝ) ≠ 0 by norm_num)
    (Eq.trans h (Eq.symm k))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with a|a
  · exact Or.inl (by linarith only [a])
  exact Or.inr (by linarith only [a])

theorem Compatible.transfer (h : Compatible M p t e)
    (k : Jet 8 q s p t) : Compatible M q s e := by
  have ht := (term_jet _ _ _ _ _).mp k
  unfold Compatible sumAt at *
  rwa [k.size,ht 4 (by decide),ht 6 (by decide),ht 8 le_rfl]

theorem spectrum {i : Data} {R : ℝ} (hv : Lift.Possible i)
    (hu : Lift.ScaleFor i M R ℓ) (h₀ : p t=i.I)
    (hj : ∀ n ≤ 20, term (chart p t) n=i.coefficient n) :
    Compatible M p t (Lift.energy i) := by
  have hi := hv.size
  have hg := hv.single.trans hv.apart
  have hf : forceAt M (p t) = i.g := by
    rw [forceAt,hu.total_strength,h₀,mul_div_cancel_left₀ _ (pow_ne_zero _ hi.ne'),
      Real.sqrt_sq hg.le]
  rw [Compatible,sumAt,hf,h₀,hj 4 (by decide),hj 6 (by decide),hj 8 (by decide)]
  change 81*(2*Lift.energy i-(i.c6-i.I*i.g))^2=28*i.c4*i.c8
  simp only [Lift.energy,Data.c4,Data.c6,Data.c8]
  ring

theorem contact (H : MaximalFlight M Q V D f)
    (hs : s∈D) (hb : lengthAt f s=0) :
    Compatible M (inertiaAt M f) s (M.energyOf Q V) := by
  obtain ⟨_,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨L,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  obtain ⟨hi,hu,he,_,hr⟩ := Lift.recover j H hL cL
  rw [←he]
  exact spectrum hi hu j.inertia hr

end Alternatives

end Impact

end Tidal.LongRange

end ThreeBody.Space
