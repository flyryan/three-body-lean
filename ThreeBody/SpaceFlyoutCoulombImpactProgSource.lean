module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBook

/-! # Matching the force coefficients and velocity products to the physical arc -/
@[expose] public section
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
namespace Program
noncomputable section

def part₁ (m : Constants) (v₀ : Rows) (n : ℕ) : Source ℝ :=
  ⟨v₀.tiltF m n,v₀.recoilF m n,v₀.outerF m n,v₀.h n,v₀.i n,v₀.j n,v₀.low m n⟩

def part₂ (m : Constants) (v₀ : Rows) (n : ℕ) : Primary ℝ :=
  ⟨v₀.a n,v₀.d n,v₀.p n,v₀.coreF m n⟩

def part₃ (v₀ : Rows) (n : ℕ) : Cross ℝ :=
  ⟨v₀.e n,v₀.f n,v₀.g n,v₀.b n,v₀.c n⟩

def part₄ (m : Constants) (v₀ : Rows) (n : ℕ) : Final ℝ :=
  ⟨v₀.sqMean m n,v₀.sqDiff m n,v₀.mean m n,v₀.drift m n⟩

def actual (m : Constants) (v₀ : Rows) : Table ℝ :=
  fun n => assemble (part₁ m v₀ n) (part₂ m v₀ n) (part₃ v₀ n) (part₄ m v₀ n)

variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
variable (I Λ : ℝ)
include l


lemma origin : seed (input (data I Λ m o))=actual m v₀ 0 := by
  simp [seed,input,data,actual,assemble,part₁,part₂,part₃,part₄,Engine.num,l.a₀,l.b₀,l.c₀,
    l.d₀,l.e₀,l.f₀,l.g₀,l.h₀,l.i₀,l.j₀,l.central.initial,l.zero_k,tilt_zero,recoil_zero,
    outer_zero,Rows.sqMean,Rows.sqDiff,offset,l.mean₀,l.drift₀]

lemma initial_step (hn : 0<n) :
    source (input (data I Λ m o)) (actual m v₀) n=part₁ m v₀ n := by
  simp only [source,input,data,lag_real,adjust_real,middle_real,quotient_real,
    Engine.num,Engine.add,Engine.sub,Engine.mul,Engine.byNat,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_zero,zero_sub,actual,assemble,part₁,part₂,part₃,part₄,Source.mk.injEq]
  refine ⟨?_,?_,?_,(l.h_step hn).symm,?_,?_,?_⟩
  · rw [l.tilt_step]
    simp only [offset]
    split <;> simp
  · rw [l.recoil_step]
    simp only [offset]
    split <;> simp
  · rw [Reduced.outer_step]
    simp only [offset]
    split <;> simp
  · split
    · subst n
      exact l.i₂.symm
    · exact (l.i_step hn (by assumption)).symm
  · split
    · subst n
      rw [l.j₆]
      ring
    · exact (l.j_step hn (by assumption)).symm
  · rw [l.low_step]
    simp only [offset]
    split <;> simp

end

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
