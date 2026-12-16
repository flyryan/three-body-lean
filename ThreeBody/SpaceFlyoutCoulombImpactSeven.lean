module

public import ThreeBody.SpaceFlyoutCoulombImpactRename

/-! # Recovery without labels from seven local scalar readings for equal inner masses -/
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

theorem Often.order (h : Often M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f) (hg : M.G=N.G) :
    ∃ P Z g, Renamed N Q' V' f' M P Z g ∧ Joint M M f g D' R := by
  have ha {K : Masses} {P Z : Triple3} {g : ℝ → Triple3}
      (hj : Joint M K f g D' R) (hk : M.G=K.G) (hc : Cycled N Q' V' f' K P Z g) :
      ∃ A B w, Renamed N Q' V' f' M A B w ∧ Joint M M f w D' R := by
    have hm := (hj.exact H (hc.maximal H') ho (r:=1) ⟨one_pos,by simp [hk]⟩).2.2.2
    rcases order_pair (same_scale.mp hm) hk with he|he
    · subst K
      exact ⟨P,Z,g,Or.inl hc,hj⟩
    have hw : Renamed N Q' V' f' (reverse K) (Relabel.flip P) (Relabel.flip Z) (swap g) :=
      Or.inr hc
    rw [←he] at hw
    exact ⟨_,_,_,hw,by simpa only [he] using hj.swap_inner⟩
  rcases h.cycle H H' ho with hj|hj|hj
  · exact ha (P:=Q') (Z:=V') hj hg (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  · exact ha (P:=labels Q') (Z:=labels V') hj hg (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
  exact ha (P:=labels (labels Q')) (Z:=labels (labels V')) hj hg
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))

def Reconstruction (M N : Masses) (Q' V' : Triple3) (D D' : Set ℝ)
    (f f' : ℝ → Triple3) (R : ℝ → ℝ → Prop) : Prop :=
  ∃ P Z g, Renamed N Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧
    ∃ s t, R s t ∧ Linked M D D' f g s t

lemma Renamed.reconstruct (h : Renamed N Q' V' f' M Q V f)
    (H' : MaximalFlight N Q' V' D' f') {g : ℝ → Triple3} (hr : R s t)
    (hq : Resolved M D D' g f s t) : Reconstruction M N Q' V' D D' g f' R := by
  rcases hq with hh|⟨hm,hh⟩
  · exact ⟨Q,V,f,h,h.maximal H',s,t,hr,hh⟩
  have hi := h.swap_equal hm
  exact ⟨_,_,_,hi,hi.maximal H',s,t,hr,hh⟩

theorem Often.symmetric (h : Often M N f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight N Q' V' D' f') (ho : Outcome D f)
    (hg : M.G=N.G) (hm : M.m₂=M.m₃) :
    Reconstruction M N Q' V' D D' f f' R := by
  obtain ⟨_,_,_,hw,hj⟩ := h.order H H' ho hg
  obtain ⟨z,hz,hq⟩ := (hj.symmetric H (hw.maximal H') ho hm).exists
  exact hw.reconstruct H' hz hq

theorem Reconstruction.history (h : Reconstruction M N Q' V' D D' f f' Eq) :
    ∃ P Z g, Renamed N Q' V' f' M P Z g ∧ MaximalFlight M P Z D' g ∧ History M D D' f g := by
  obtain ⟨P,Z,g,hg,hp,s,_,rfl,hl⟩ := h
  exact ⟨P,Z,g,hg,hp,hl.history⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
