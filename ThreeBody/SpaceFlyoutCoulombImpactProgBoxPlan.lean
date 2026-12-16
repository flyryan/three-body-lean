module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxDifference

/-! # Preconditioning the polynomial system on a certified small box -/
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
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
/-- A trial center and right preconditioner. All entries have the same
binary scale. The image of the ball of inner radius r will lie inside
the coordinate box of outer radius b. -/
structure Plan (d : ℕ) where
  c : Fin d → ℤ
  B : Fin d → Fin d → ℤ
  r : ℤ
  b : ℤ

variable {d₀ : ℕ}

namespace Plan
variable (j : Plan d₀)

def start (i : Fin d₀) : Ball := ⟨j.c i,0⟩
def region (i : Fin d₀) : Ball := ⟨j.c i,j.b⟩
def column (k i : Fin d₀) : Duo := ⟨j.region i,⟨j.B i k,0⟩⟩

noncomputable def radius := Enclosures.read bits j.r
noncomputable def move (x : Point d₀) (i : Fin d₀) : ℝ :=
  Enclosures.read bits (j.c i)+∑ k, Enclosures.read bits (j.B i k)*x k

def Fits : Prop :=
  0≤j.r ∧ ∀ i k, (d₀:ℤ)*|j.B i k| * j.r≤j.b*den bits

lemma zero (i : Fin d₀) : j.move 0 i=Enclosures.read bits (j.c i) := by simp [move]

lemma starts (i : Fin d₀) : Holds bits (j.start i) (j.move 0 i) := by
  simp [zero,start,Holds,Enclosures.read]

lemma radius_nonneg (h : j.Fits) : 0≤j.radius := by
  have h₀ := h.1
  unfold radius Enclosures.read
  exact mul_nonneg (by exact_mod_cast h₀) (gap_pos _).le

lemma cell (h : j.Fits) (i k : Fin d₀) :
    d₀*|Enclosures.read bits (j.B i k)| * j.radius≤Enclosures.read bits j.b := by
  have hh := read_mono (bits+bits) (h.2 i k)
  rw [read_mul,read_mul,read_den,mul_one, mul_comm (d₀:ℤ),
    scaled,read_abs,mul_comm _ (d₀:ℝ)] at hh
  exact hh

lemma inside (h : j.Fits) (x : Point d₀) (hx : ‖x‖≤j.radius) (i : Fin d₀) :
    Holds bits (j.region i) (j.move x i) := by
  simp only [region,move,Holds,add_sub_cancel_left]
  have hn := Fintype.card_pos_iff.mpr (show Nonempty (Fin d₀) from ⟨i⟩)
  rw [Fintype.card_fin] at hn
  calc
    _ ≤ ∑ k, |Enclosures.read bits (j.B i k)*x k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d₀, Enclosures.read bits j.b / d₀ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,le_div_iff₀ (by positivity : (0:ℝ)<d₀),mul_comm,←mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        ((show |x k| ≤ ‖x‖ by simpa using norm_le_pi_norm x k).trans hx)
          (by positivity)).trans (j.cell h i k)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by positivity)

lemma track (h : j.Fits) (i : Fin d₀) :
    Tracks j.radius (fun k => j.column k i) (fun x => j.move x i) := by
  constructor
  · exact fun x hx _ => j.inside h x hx i
  intro x y _ _
  refine ⟨fun k => Enclosures.read bits (j.B i k),fun k => ?_,?_⟩
  · simp [column,Holds,Enclosures.read]
  simp only [move,add_sub_add_left_eq_sub,mul_sub,Finset.sum_sub_distrib]

end Plan

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
