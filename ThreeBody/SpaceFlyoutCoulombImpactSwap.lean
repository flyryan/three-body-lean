module

public import ThreeBody.SpaceFlyoutCoulombImpactHeading
public import ThreeBody.SpatialCongruenceTranspose

/-! # Reversing the inner edge exactly preserves the external data -/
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
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}
open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)
variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

lemma masses_eq (h : M.G=N.G) (h₁ : M.m₁=N.m₁) (h₂ : M.m₂=N.m₂) (h₃ : M.m₃=N.m₃) :
    M=N := by
  cases M; cases N
  simp only at h h₁ h₂ h₃
  subst_vars
  rfl

lemma order_pair (h : Echo.SamePair M N) (hg : M.G=N.G) : M=N ∨ M=reverse N := by
  rcases h with ⟨h₁,⟨h₂,h₃⟩|⟨h₂,h₃⟩⟩
  · exact Or.inl (masses_eq hg h₁ h₂ h₃)
  exact Or.inr (masses_eq hg h₁ h₂ h₃)

lemma symmetric_eq (h : M.m₂=M.m₃) : reverse M=M :=
  masses_eq rfl rfl h.symm h

lemma swap_norm (f : ℝ → Triple3) (t : ℝ) : lengthAt (swap f) t=lengthAt f t :=
  norm_sub_rev _ _

lemma swap_pair (f : ℝ → Triple3) (t : ℝ) : pair (swap f t)= -pair (f t) :=
  (neg_sub _ _).symm

lemma swap_jacobi (M : Masses) (f : ℝ → Triple3) :
    jacobi (reverse M) (swap f)=jacobi M f := by
  funext t
  simp only [jacobi,Flyout.offset,swap_pair,smul_neg,sub_neg_eq_add]
  rw [show Flyout.right (reverse M)=Flyout.left M by
    change M.m₂/(M.m₃+M.m₂)=M.m₂/(M.m₂+M.m₃)
    rw [add_comm],show Flyout.left M=1-Flyout.right M from eq_sub_of_add_eq (Flyout.split M)]
  simp only [swap,Relabel.flip,pair]
  module

lemma swap_inertia (M : Masses) (f : ℝ → Triple3) :
    inertiaAt (reverse M) (swap f)=inertiaAt M f :=
  funext fun _ => Congruence.Transpose.spread _ _

lemma Complete.swap_inner (H : Complete M e D f) : Complete (reverse M) e D (swap f) := by
  refine ⟨Congruence.Transpose.flight H.toFlight,?_⟩
  intro I g G h
  apply H.maximal (Congruence.Transpose.flight G)
  exact fun t ht => congrArg Relabel.flip (h ht)

lemma Sight.swap_inner (j : Sight M e D f t d) : Sight (reverse M) e D (swap f) t (-d) := by
  refine ⟨⟨Congruence.Transpose.flight j.flight,j.here,(swap_norm f t).trans j.zero⟩,
    (norm_neg d).trans j.unit,?_⟩
  simp only [swap_norm,swap_pair,smul_neg]
  exact j.ray.neg

lemma Joint.swap_inner (h : Joint M N f f' D' R) :
    Joint M (reverse N) f (swap f') D' R := by
  unfold Joint
  simp only [swap_inertia,swap_norm]
  exact h

end Impact

end Tidal.LongRange

end ThreeBody.Space
