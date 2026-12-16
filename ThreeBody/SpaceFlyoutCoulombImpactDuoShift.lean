module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoHigh

/-! # Higher-order transfer to physical distances and work -/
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

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l
lemma next_power : Diff τ 7 (P0 M f) (P0 N f') 0 := by
  have hd := l.strong_large.power (toLead0 l.j.large_limit) (toLead0 l.k.large_limit) 2
  rw [Nat.zero_mul,Nat.add_zero,show (2:ℕ)+1=3 by rfl] at hd
  have hr := l.k.large_limit
  rw [←l.initial_large] at hr
  have hh := ((l.strong_outer.lower (by decide : 7<12)).div_common (hd.lower (by decide : 7<15)) l.outer_limit
    (l.j.large_limit.pow 3) (hr.pow 3) (pow_pos l.j.large_pos _).ne').scale
      (-(Inertia.marker M)⁻¹)
  rw [zero_div,mul_zero] at hh
  apply hh.eq
  · filter_upwards [l.j.reach_limit.eventually (lt_mem_nhds l.j.radius_pos)] with t ht
    have ht' : 0<reach M f t := ht
    have hm := outer_pos M
    have hz := A0_pos M
    rw [large_eq,largeAxis,outerFlow,P0]
    field_simp
  filter_upwards [l.k.reach_limit.eventually (lt_mem_nhds l.k.radius_pos)] with t ht
  have ht' : 0<reach N f' t := ht
  have hm := outer_pos N
  have hz := A0_pos N
  rw [l.outer,large_eq,largeAxis,outerFlow,P0]
  field_simp

lemma refit {m : ℕ}
    (h : Diff τ n (fun t => binding M^(m+1)*p t) (fun t => binding N^(m+1)*q t) a)
    (hq : ∃ v, Tendsto q (𝓝[≠] τ) (𝓝 v)) (hn : n ≤ 11) :
    Diff τ (2*(m+1)+n) (fun t => lengthAt f t^(m+1)*p t)
      (fun t => lengthAt f' t^(m+1)*q t) (α^(m+1)*a) := by
  obtain ⟨v,hv⟩ := hq
  have hd := (l.strong_small.power l.fst l.snd m).zero
    (show 2*(m+1)+n≤13+2*m by omega)
  have hh := hd.mul h (l.fst.power (m+1)) (toLead0 (hv.const_mul (binding N^(m+1))))
    (Nat.add_zero _) rfl
  rw [zero_mul,zero_add] at hh
  apply hh.eq
  · have hp := binding_pos M
    filter_upwards with t
    rw [smallAxis,div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne']
  have hp := binding_pos N
  filter_upwards with t
  rw [smallAxis,div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne']

lemma extend {i k : ℕ} {v : ℝ}
    (h : Diff τ n (fun t => pedestal M f τ (i+1) (k+1) a*p t)
      (fun t => pedestal N f' τ (i+1) (k+1) b*q t) c)
    (hp : Tendsto p (𝓝[≠] τ) (𝓝 r))
    (hq : Tendsto q (𝓝[≠] τ) (𝓝 v)) (hn : n≤9) :
    Diff τ (2*(i+1)+n)
      (fun t => lengthAt f t^(i+1)*(a*(p t/reach M f t^(k+1))))
      (fun t => lengthAt f' t^(i+1)*(b*(q t/reach N f' t^(k+1)))) (α^(i+1)*c) := by
  have hh := l.freeze h (hp.const_mul _) k (by omega)
  apply l.refit _ ⟨_,(hq.div (l.k.reach_limit.pow (k+1))
    (pow_pos l.k.radius_pos _).ne').const_mul b⟩ (by omega)
  exact hh.eq (Eventually.of_forall (l.j.thaw p _ _ a)) (Eventually.of_forall (l.k.thaw q _ _ b))


end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
