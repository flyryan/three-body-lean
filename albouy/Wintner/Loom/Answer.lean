module

public import Loom.Resolve

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt Horizon
open Beam Finset Ridge Wake Sail
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable (p : Wake.Deck m u b L x y z k a)
include p

theorem still (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : ¬Chords.LocalAffine I q) :
    Quiet m u y ∧ Tack.Frame m B₁ := by
  have t : Quiet m u y := by
    intro h j r
    by_contra k
    exact e (p.affine s l f j r k)
  obtain ⟨Z,d,r,w⟩ := gapped p s l f t e
  exact ⟨t,key p t d r w⟩

theorem limiting (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : ¬Chords.LocalAffine I q) :
    ∃ (σ : Equiv.Perm Label) (o : Bool),Choice σ o ∧ (∀ i,m (σ i)=m i) ∧
      (∀ i,A₁ (σ i)=polarity o*A₁ i) ∧ (∀ i,B₁ (σ i)= -polarity o*B₁ i) ∧
      (∀ i j,(b (σ i)-b (σ j)) ⬝ᵥ z= -polarity o*((b i-b j) ⬝ᵥ z)) := by
  obtain ⟨_,σ,o,r,h,t,w⟩ := still p s l f e
  refine ⟨σ,o,r,h,w A₁ (around p).zeroX ?_,t,?_⟩
  · rw [←show link m B₁ A₁=∑ i,m i*B₁ i*A₁ i from rfl,link_comm]
    exact (around p).normal
  · intro i j
    simp only [sub_dotProduct,←show ∀ i,angle b z i=b i ⬝ᵥ z from fun _=>rfl]
    unfold site at t
    rw [p.tilt,p.tilt,←diff m _ (σ i) (σ j),←diff m _ i j,t,t,mul_sub]

end Loom
