module

public import Shuttle.Coordinates

@[expose] public section
noncomputable section
namespace Shuttle
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}

variable (p : Wake.Deck m u b L x y z k a) (w : Warp m (site m u y) τ o)
include p w

lemma motion : Linked τ x o u := by
  have A := w.even A₁ (around p).zeroX ((link_comm _ _ _).trans (around p).normal)
  have B := w.flip
  intro i j
  have d₁ : (u (τ i)-u (τ j)) ⬝ᵥ x=polarity o*((u i-u j) ⬝ᵥ x) := by
    have w : A₁ (τ i)-A₁ (τ j)=polarity o*(A₁ i-A₁ j) := by rw [A,A,mul_sub]
    simp only [site,diff,angle] at w
    simpa only [sub_dotProduct] using w
  have d₂ : (u (τ i)-u (τ j)) ⬝ᵥ y= -polarity o*((u i-u j) ⬝ᵥ y) := by
    have w : B₁ (τ i)-B₁ (τ j)= -polarity o*(B₁ i-B₁ j) := by rw [B,B,mul_sub]
    simp only [site,diff,angle] at w
    simpa only [sub_dotProduct] using w
  refine (p.axes _ (p.flat i j)).trans (Eq.trans ?_ (p.axes _ ?_).symm)
  · rw [alone p.norm,collective p.xy,d₁,d₂,←mul_assoc,neg_mul_neg,
      ←mul_assoc,polarity_sq,one_mul,one_mul]
  rw [collective p.xz,p.flat,mul_zero]


lemma height (i : Label) : alter τ x o b i ⬝ᵥ z=b i ⬝ᵥ z := by
  have a : angle (b-alter τ x o b) z 0=0 := by
    simp only [angle,Pi.sub_apply,alter,Four.image,Horizon.shift,sub_add_cancel,sub_self,
      zero_dotProduct]
  have l := step_move b τ x z o (collective p.xz o) i 0
  have e : angle b z (τ i)-angle b z (τ 0)= -polarity o*(angle b z i-angle b z 0) := by
    have y := w.flip
    unfold site at y
    rw [p.tilt,p.tilt,←diff m _ (τ i) (τ 0),←diff m _ i 0,y,y,mul_sub]
  rw [a,e,sub_zero,←mul_assoc,neg_mul_neg,polarity_sq,one_mul,sub_self] at l
  exact Eq.symm (sub_eq_zero.mp (by simpa only [angle,Pi.sub_apply,sub_dotProduct] using l))

lemma pair (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) :
    ∃ q' v',Shadow.Duo m I q v q' v' u b (alter τ x o b) :=
  Shadow.duo 0 _ s l f w.same (motion p w)

end Shuttle
