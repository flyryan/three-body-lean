module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesBary

/-! # Weighted reciprocal recurrence in the two-dimensional quotient -/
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
namespace Rows
variable (v₀ : Rows) (m : Constants)

def adjustMean (n : ℕ) :=
  correction (v₀.sqMean m) (v₀.mean m) n+
    m.mix*correction (v₀.sqDiff m) (v₀.drift m) n

def adjustDiff (n : ℕ) :=
  correction (v₀.sqMean m) (v₀.drift m) n+
    correction (v₀.sqDiff m) (v₀.mean m) n-
    m.shift*correction (v₀.sqDiff m) (v₀.drift m) n

def predictMean (n : ℕ) :=
  -(3/2:ℝ)*v₀.sqMean m n-v₀.adjustMean m n/(2*n)

def predictDiff (n : ℕ) :=
  -(3/2:ℝ)*v₀.sqDiff m n-v₀.adjustDiff m n/(2*n)

lemma distribute (t : ℝ) (ht : t^2=m.mix-m.shift*t) (φ : Coeff)
    (hφ : ∀ n, φ n=v₀.mean m n+t*v₀.drift m n) (n : ℕ) :
    correction (v₀.side t) φ n=v₀.adjustMean m n+t*v₀.adjustDiff m n := by
  simp only [adjustMean,adjustDiff,correction,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v₀.interpolate m t ht,hφ]
  linear_combination ((2*(n:ℝ)+(i+1))*v₀.sqDiff m (i+1)*v₀.drift m (n-(i+1))) * ht

lemma predict_at (t : ℝ) (ht : t^2=m.mix-m.shift*t) (φ : Coeff)
    (hφ : ∀ n, φ n=v₀.mean m n+t*v₀.drift m n)
    (h : Reciprocal (v₀.side t) φ) (hs : v₀.side t 0=1) (hn : 0<n) :
    v₀.mean m n+t*v₀.drift m n=v₀.predictMean m n+t*v₀.predictDiff m n := by
  rw [← hφ n,h.next hs hn,v₀.distribute m t ht φ hφ,v₀.interpolate m t ht,
    predictMean,predictDiff]
  ring

end Rows

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

lemma both (hn : 0<n) :
    v₀.mean m n=v₀.predictMean m n ∧ v₀.drift m n=v₀.predictDiff m n := by
  have p := v₀.predict_at m (m.c*m.k) (by rw [Constants.mix,Constants.shift];ring)
    v₀.q l.left_eq l.first (l.side₀ _) hn
  have q := v₀.predict_at m (-m.b*m.k) (by rw [Constants.mix,Constants.shift];ring)
    v₀.s l.right_eq l.second (l.side₀ _) hn
  have w : v₀.drift m n=v₀.predictDiff m n := by
    apply mul_left_cancel₀ l.nz
    linear_combination p-q-(m.k*(v₀.drift m n-v₀.predictDiff m n))*l.split
  rw [w] at p
  exact ⟨add_right_cancel p,w⟩

lemma mean_step (hn : 0<n) :
    v₀.mean m n= -(3/2:ℝ)*v₀.sqMean m n-v₀.adjustMean m n/(2*n) :=
  (l.both hn).1

lemma drift_step (hn : 0<n) :
    v₀.drift m n= -(3/2:ℝ)*v₀.sqDiff m n-v₀.adjustDiff m n/(2*n) :=
  (l.both hn).2

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
