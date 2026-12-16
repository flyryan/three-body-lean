module

public import ThreeBody.SpaceFlyoutCoulombImpactResidue

/-! # Three distinct strengths label the masses and determine them individually -/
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
lemma ordered_of (h : Listed M N) (h₁ : Listed M N₁) (h₂ : Listed M N₂)
    (a₁ : signature N ≠ signature N₁) (a₂ : signature N ≠ signature N₂)
    (a₃ : signature N₁ ≠ signature N₂) : Ordered M N.m₁ N₁.m₁ N₂.m₁ := by
  refine ⟨N,h,rfl,?_⟩
  rcases h.relative h₁ with rfl|rfl|rfl
  · exact (a₁ rfl).elim
  · rcases h.relative h₂ with rfl|rfl|rfl
    · exact (a₂ rfl).elim
    · exact (a₃ rfl).elim
    exact Or.inl ⟨rfl,rfl⟩
  rcases h.relative h₂ with rfl|rfl|rfl
  · exact (a₂ rfl).elim
  · exact Or.inr ⟨rfl,rfl⟩
  exact (a₃ rfl).elim

def code (G b c : ℝ) := 2/9*G^2*blend b c

lemma Ordered.encode (j : Ordered M a b c) :
    Slot M (code M.G b c) (√((M.G*M.total)^2*(a*(b+c)/M.total)^3)) a := by
  have ht := j.total
  obtain ⟨N,hN,rfl,h⟩ := j
  have hg := listed_gravity hN
  refine ⟨N,hN,?_,?_,rfl⟩
  · rw [sig_eq,hg,code]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [blend]
      ring
    rw [blend_swap,blend]
    ring
  have hsum : b+c=N.m₂+N.m₃ := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact add_comm _ _
  have htot : M.total=N.total := by rw [ht,add_assoc,hsum,←add_assoc]; rfl
  rw [htot,hsum,marker,outerMass,hg]

lemma Ordered.first_pos (j : Ordered M a b c) : 0 < a := by
  obtain ⟨N,_,rfl,_⟩ := j
  exact N.h₁

/-- Algebraic inversion of the three measured strengths. -/
structure Calibrated (G η β α a b c : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  A : η=code G b c
  B : β=code G c a
  C : α=code G a b

lemma uncode (hg : 0 < h) (hc : code h a b = code h u v) :
    blend a b = blend u v :=
  mul_left_cancel₀ (by positivity : 2/9*h^2 ≠ 0) hc

theorem Calibrated.unique (hg : 0 < h) (j : Calibrated h η β α a b c)
    (k : Calibrated h η β α a₀ c₀ c₁) : a=a₀ ∧ b=c₀ ∧ c=c₁ := by
  have he := uncode hg (j.B.symm.trans k.B)
  rw [blend_swap,blend_swap c₁ a₀] at he
  exact triple_unique j.pa j.pb j.pc k.pa k.pb k.pc
    (uncode hg (j.A.symm.trans k.A)) he (uncode hg (j.C.symm.trans k.C))

end Impact

end Tidal.LongRange

end ThreeBody.Space
