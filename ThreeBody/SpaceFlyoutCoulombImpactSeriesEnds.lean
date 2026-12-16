module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesSeed

/-! # Isolating the upper coefficient in every inverse cube -/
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
/-- Convolution with its two endpoints omitted. -/
def mid (u v : Coeff) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1), u (i+1)*v (n-(i+1))

def correction (u v : Coeff) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1), (2*n+((i:ℝ)+1))*u (i+1)*v (n-(i+1))

lemma ends (u v : Coeff) (hn : 0<n) :
    convolution u v n=u n*v 0+u 0*v n+mid u v n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [convolution,Finset.sum_range_succ,Finset.sum_range_succ',mid]
  simp only [Nat.succ_eq_add_one,Nat.sub_self,Nat.sub_zero,Nat.add_sub_cancel]
  ring

lemma mid_rate (u v : Coeff) (n : ℕ) :
    2*mid u (weight v) n+3*mid (weight u) v n=correction u v n := by
  rw [mid,mid,correction,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : i+1≤n := by have := Finset.mem_range.mp hi; omega
  simp only [weight,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one]
  ring

lemma Reciprocal.next {u v : Coeff} (j : Reciprocal u v) (hz : u 0=1) (hn : 0<n) :
    v n = -(3/2:ℝ)*u n-correction u v n/(2*n) := by
  have h₁ := j.recurrence n
  have h₂ := mid_rate u v n
  rw [ends _ _ hn,ends _ _ hn,hz,j.initial] at h₁
  have h₀ : 0 < (n:ℝ) := by positivity
  change 2*(u n*(((0:ℕ):ℝ)*v 0)+1*((n:ℝ)*v n)+mid u (weight v) n)+
    3*((n:ℝ)*u n*1+((0:ℕ):ℝ)*u 0*v n+mid (weight u) v n)=0 at h₁
  push_cast at h₁
  field_simp
  linarith only [h₁,h₂]

structure Orbit (m : Constants) (o : Initial) (v₀ : Rows) : Prop
    extends Equations m v₀, Seeded o v₀

namespace Orbit
variable {m : Constants} {o : Initial} {v₀ : Rows} (j₀ : Orbit m o v₀)
include j₀

lemma zero_k : v₀.coreF m 0=0 := by
  norm_num [Rows.coreF,constant,offset,j₀.central.initial]

lemma side₀ (k : ℝ) : v₀.side k 0=1 := by
  simp [Rows.side,offset,j₀.c₀]

lemma first_cube (hn : 0<n) :
    v₀.p n= -(3/2:ℝ)*v₀.a n-correction v₀.a v₀.p n/(2*n) :=
  j₀.central.next j₀.a₀ hn

lemma b_cube (hn : 0<n) :
    v₀.q n= -(3/2:ℝ)*v₀.side (m.c*m.k) n-
      correction (v₀.side (m.c*m.k)) v₀.q n/(2*n) :=
  j₀.first.next (j₀.side₀ _) hn

lemma c_cube (hn : 0<n) :
    v₀.s n= -(3/2:ℝ)*v₀.side (-m.b*m.k) n-
      correction (v₀.side (-m.b*m.k)) v₀.s n/(2*n) :=
  j₀.second.next (j₀.side₀ _) hn

end Orbit

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
