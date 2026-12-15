module

public import ThreeBody.SpaceFlyoutCoulombEquivariance

/-! # Relative coordinates for collinear and isosceles symmetries -/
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
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}
open Isosceles
open Ejection.Frame (send)
variable {A : Triple3 → Triple3} {C : Triple3 → Prop}

def AxialState (M : Masses) (d : E) (P : Triple3) :=
  moment d (pair P) = 0 ∧ moment d (Flyout.offset M P) = 0

def PlaneState (M : Masses) (d : E) (P : Triple3) :=
  moment d (pair P) = 0 ∧ ⟪Flyout.offset M P,d⟫ = 0

lemma send_edges (F : E →ₗᵢ[ℝ] E) (M : Masses) (P : Triple3) :
    pair (send F P) = F (pair P) ∧
    Flyout.offset M (send F P) = F (Flyout.offset M P) := by
  simp only [pair,send,Flyout.offset,map_sub,map_smul]
  exact ⟨trivial,trivial⟩

lemma exchange_edges (he : M.m₂ = M.m₃) (P : Triple3) :
    pair (Exchange.labels P) = - pair P ∧
    Flyout.offset M (Exchange.labels P) = Flyout.offset M P := by
  rw [Flyout.offset_eq,Flyout.offset_eq,(imbalance M).mpr he]
  simp only [pair,Exchange.labels,neg_sub]
  rw [add_comm]
  exact ⟨trivial,rfl⟩

lemma axial_reflection (M : Masses) (hd : ‖d‖ = 1) :
    Reflection M (send (halfTurn hd)) (AxialState M d) := by
  refine ⟨fun _ _ _ h => Ejection.Frame.flight _ h,fun _ _ _ h =>
    Ejection.Frame.three_rate _ h,?_⟩
  intro P
  obtain ⟨hx,hy⟩ := send_edges (halfTurn hd) M P
  rw [centered_match,hx,hy,eq_comm (a:=pair P),eq_comm (a:=Flyout.offset M P),
    half_fixed,half_fixed,AxialState]

lemma normal_reflection (hd : ‖d‖ = 1) (he : M.m₂ = M.m₃) :
    Reflection M (fun P => send (mirror hd) (Exchange.labels P)) (PlaneState M d) := by
  refine ⟨?_,fun _ _ _ h => Ejection.Frame.three_rate _ (Exchange.rate h),?_⟩
  · intro e D f hf
    have h := Ejection.Frame.flight (mirror hd) (Exchange.flight hf)
    rwa [Exchange.same he] at h
  intro P
  obtain ⟨hx,hy⟩ := send_edges (mirror hd) M (Exchange.labels P)
  obtain ⟨h₁,h₂⟩ := exchange_edges he P
  rw [centered_match,hx,hy,h₁,h₂,eq_comm (a:=pair P),eq_comm (a:=Flyout.offset M P),
    signed_fixed,mirror_fixed,PlaneState]

end Tidal.LongRange

end ThreeBody.Space
