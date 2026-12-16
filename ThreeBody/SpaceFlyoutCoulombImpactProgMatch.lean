module

public import ThreeBody.SpaceFlyoutCoulombImpactProgSource

/-! # The Gram and reciprocal series agree with the arithmetic update -/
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
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
variable (I Λ : ℝ)
include l


lemma primary_step (hn : 0<n) :
    primary (input (data I Λ m o)) (actual m v₀) n (part₁ m v₀ n) =
      part₂ m v₀ n := by
  have ha : (if n=2 then o.a₂ else
      2*(v₀.h n+v₀.low m n+mid (v₀.coreF m) v₀.a n+
        v₀.tiltF m n*o.z+mid (v₀.tiltF m) v₀.b n)/(n*(n+1)-6:ℝ))=v₀.a n := by
    split
    · subst n
      exact l.a₂.symm
    · exact (l.a_step hn (by assumption)).symm
  simp only [primary,input,data,adjust_real,middle_real,quotient_real,Engine.num,
    Engine.add,Engine.sub,Engine.mul,Engine.byNat,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_zero,zero_sub,actual,assemble,part₁,part₂,part₃,part₄,ha,
    Primary.mk.injEq]
  exact ⟨trivial,(l.d_step _).symm,(l.first_cube hn).symm,(l.diagonal hn).symm⟩

lemma cross_step (hn : 0<n) :
    mixed (input (data I Λ m o)) (actual m v₀) n (part₁ m v₀ n) (part₂ m v₀ n) =
      part₃ v₀ n := by
  have hf : (if n=3 then 3*(o.f₃/3) else
      (v₀.i n+v₀.recoilF m n+mid (v₀.recoilF m) v₀.a n+
        v₀.outerF m n*o.z+mid (v₀.outerF m) v₀.b n)/(n-3:ℝ))=v₀.f n := by
    split
    · subst n
      rw [l.f₃]
      ring
    · exact (l.f_step hn (by assumption)).symm
  have hg : (if n=3 then 3*(o.g₃/3) else
      (v₀.j n+v₀.recoilF m n*o.z+mid (v₀.recoilF m) v₀.b n+
        v₀.outerF m n+mid (v₀.outerF m) v₀.c n)/(n-3:ℝ))=v₀.g n := by
    split
    · subst n
      rw [l.g₃]
      ring
    · exact (l.g_step hn (by assumption)).symm
  simp only [mixed,input,data,middle_real,quotient_real,Engine.num,Engine.add,
    Engine.mul,Engine.byNat,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    actual,assemble,part₁,part₂,part₃,part₄,hf,hg,←l.e_step hn,
    ←l.b_step hn,←l.c_step hn]

lemma final_step (hn : 0<n) :
    completeSides (input (data I Λ m o)) (actual m v₀) n (part₃ v₀ n)=part₄ m v₀ n := by
  simp only [completeSides,input,data,lag_real,adjust_real,Engine.num,Engine.add,Engine.sub,
    Engine.mul,Engine.byNat,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_sub,
    actual,assemble,part₁,part₂,part₃,part₄,Final.mk.injEq]
  exact ⟨rfl,rfl,(l.mean_step hn).symm,(l.drift_step hn).symm⟩

theorem actual_step (hn : 0<n) :
    step (input (data I Λ m o)) (actual m v₀) n=actual m v₀ n := by
  simp only [step,initial_step l I Λ hn,primary_step l I Λ hn,cross_step l I Λ hn,
    final_step l I Λ hn]
  rfl

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
