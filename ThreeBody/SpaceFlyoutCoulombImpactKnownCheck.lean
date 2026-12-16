module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownArith

/-! # Complete bisection of closed parameter boxes -/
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
namespace Resolution

namespace Band

def above (x : Band) : Bool := decide (0<x.lo)
def below (x : Band) : Bool := decide (x.hi<0)
def empty (x : Band) : Bool := decide (x.hi<x.lo)
def misses (x : Band) : Bool := x.above || x.below

variable {x₀ y₀ z₀ : Band} {d₀ : ℝ}

theorem not_above (h : x₀.contains d₀) (ha : d₀≤0) : x₀.above = false := by
  have hle := le_trans h.1 (mul_nonpos_of_nonpos_of_nonneg ha unit_pos.le)
  have hi : x₀.lo ≤ 0 := by exact_mod_cast hle
  exact decide_eq_false (not_lt_of_ge hi)

theorem not_below (h : x₀.contains d₀) (ha : 0≤d₀) : x₀.below = false := by
  have hle := le_trans (mul_nonneg ha unit_pos.le) h.2
  have hi : 0 ≤ x₀.hi := by exact_mod_cast hle
  exact decide_eq_false (not_lt_of_ge hi)

theorem not_empty (h : x₀.contains d₀) : x₀.empty = false := by
  have hi : x₀.lo ≤ x₀.hi := by exact_mod_cast h.1.trans h.2
  exact decide_eq_false (not_lt_of_ge hi)

theorem not_miss (h : x₀.contains d₀) (ha : d₀=0) : x₀.misses = false := by
  rw [misses,not_above h ha.le,not_below h ha.ge]
  rfl

theorem not_both {b₀ b₁ : Bool} (h : b₀=true → b₁=false) : (b₀ && b₁) = false := by
  cases hb : b₀
  · rfl
  exact h hb

/-- A finite bisection plan. A leaf requests a check on the entire
remaining closed box. Every split certifies both children. -/
inductive Guide where
  | leaf
  | x (l r : Guide)
  | y (l r : Guide)
  | z (l r : Guide)

def scan (test : Band → Band → Band → Bool) : Guide → Band → Band → Band → Bool
  | .leaf, a,b,c => test a b c
  | .x l r, a,b,c => scan test l a.lower b c && scan test r a.upper b c
  | .y l r, a,b,c => scan test l a b.lower c && scan test r a b.upper c
  | .z l r, a,b,c => scan test l a b c.lower && scan test r a b c.upper

def Survives (test : Band → Band → Band → Bool) (a b c : ℝ) : Prop :=
  ∀ u v w, u.contains a → v.contains b → w.contains c → test u v w = false

def Clear (test : Band → Band → Band → Bool) (x y z : Band) : Prop :=
  ∀ {a b c : ℝ}, Survives test a b c → x.contains a → y.contains b → z.contains c → False

variable {test : Band → Band → Band → Bool}

lemma joinX (h₀ : Clear test x₀.lower y₀ z₀) (h₁ : Clear test x₀.upper y₀ z₀) :
    Clear test x₀ y₀ z₀ := by
  intro a b c h ha hb hc
  exact (cut ha).elim (fun g => h₀ h g hb hc) (fun g => h₁ h g hb hc)

lemma joinY (h₀ : Clear test x₀ y₀.lower z₀) (h₁ : Clear test x₀ y₀.upper z₀) :
    Clear test x₀ y₀ z₀ := by
  intro a b c h ha hb hc
  exact (cut hb).elim (fun g => h₀ h ha g hc) (fun g => h₁ h ha g hc)

lemma joinZ (h₀ : Clear test x₀ y₀ z₀.lower) (h₁ : Clear test x₀ y₀ z₀.upper) :
    Clear test x₀ y₀ z₀ := by
  intro a b c h ha hb hc
  exact (cut hc).elim (fun g => h₀ h ha hb g) (fun g => h₁ h ha hb g)

theorem checked (path : Guide) (h : scan test path x₀ y₀ z₀=true) :
    Clear test x₀ y₀ z₀ := by
  induction path generalizing x₀ y₀ z₀ with
  | leaf =>
    intro a b c hs ha hb hc
    rw [scan,hs _ _ _ ha hb hc] at h
    contradiction
  | x _ _ ih₀ ih₁ =>
    rw [scan,Bool.and_eq_true] at h
    exact joinX (ih₀ h.1) (ih₁ h.2)
  | y _ _ ih₀ ih₁ =>
    rw [scan,Bool.and_eq_true] at h
    exact joinY (ih₀ h.1) (ih₁ h.2)
  | z _ _ ih₀ ih₁ =>
    rw [scan,Bool.and_eq_true] at h
    exact joinZ (ih₀ h.1) (ih₁ h.2)

theorem domain {hi : ℤ} {a : ℝ} (h₀ : 0≤a) (h₁ : a≤(hi:ℝ)/unit) :
    contains ⟨0,hi⟩ a := by
  simpa only [contains,Int.cast_zero] using
    And.intro (mul_nonneg h₀ unit_pos.le) ((le_div_iff₀ unit_pos).mp h₁)

end Band

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
