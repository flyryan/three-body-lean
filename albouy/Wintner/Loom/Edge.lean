module

public import Loom.Overall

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
variable (p : Wake.Deck m u b L x y z k a)
include p

lemma yes (w : Tack.Edge A₁ B₁ d i j) : tag m u i j=angleTag a k d := by
  have f := w.rev.1
  rw [←sub_ne_zero,site,diff,sub_ne_zero] at f
  have t := w.rev.2
  simp only [Tack.size,site,diff] at t
  rw [which p f,t]

lemma no (r : 0≤d) (h : i≠j) (w : tag m u i j=angleTag a k d) :
    Tack.Edge A₁ B₁ d i j := by
  obtain ⟨t,s⟩ := moves p r h w
  apply Tack.Edge.rev
  unfold Tack.Edge Tack.size
  rw [←sub_ne_zero]
  simp only [site,diff,s,sub_ne_zero,t,ne_eq,not_false_eq_true,and_self]

lemma seen (w : Tack.active A₁ B₁ d) : angleTag a k d∈bins m u := by
  obtain ⟨i,j,w⟩ := w
  rw [←yes p w]
  exact tagged m u i j

lemma inward (q : Quiet m u y) (d : ℝ) (w : Tack.active A₁ B₁ d)
    (o : Label) (e : B₁ o≠0) :
    ∃ j,Tack.Edge A₁ B₁ d o j ∧ 0<B₁ o*(B₁ o-B₁ j) := by
  obtain ⟨i,j,w⟩ := w
  have t := yes p w
  have f := overall p q ((yes p w) ▸ tagged m u i j)
  obtain ⟨l,h,loss⟩ := Ridge.step f p.mass p.disjoint t w.1 o e
  have r : 0≤d := by rw [←w.2,Tack.size]; positivity
  refine ⟨l,no p r ?_ h,?_⟩
  · rintro rfl
    simp at loss
  · rw [←neg_sub (B₁ l) (B₁ o),mul_neg]
    exact neg_pos.mpr loss

end Loom
