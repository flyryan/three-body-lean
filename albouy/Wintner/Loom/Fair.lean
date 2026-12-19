module

public import Loom.Edge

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

lemma span_id (i j : Label) :
    Tack.span A₁ B₁ i j=len (u j-u i) := by
  rw [Tack.span,len,root_real]
  simp only [site,diff,(p.norms i j).1]

lemma single (s : Tack.Edge A₁ B₁ d i j)
    (v : ∀ t,Tack.Edge A₁ B₁ d i t → t=j) :
    flow m (stripe m u (angleTag a k d)) B₁ i =
      m j*(Tack.span A₁ B₁ i j)⁻¹^3*(B₁ j-B₁ i) := by
  unfold flow
  rw [Finset.sum_eq_single_of_mem j (mem_univ _)]
  · simp only [stripe,yes p s,ite_true,stone,span_id p]
  intro t _ f
  by_cases c : t=i
  · simp [c]
  have r : 0≤d := by rw [←s.2,Tack.size]; positivity
  have w : tag m u i t≠angleTag a k d := fun h=>f (v _ (no p r (Ne.symm c) h))
  simp [stripe,w]

lemma fair (q : Quiet m u y) (d : ℝ) (i j i' j' : Label)
    (s : B₁ i=B₁ j) (t : B₁ i'=B₁ j') (_ : B₁ i≠0)
    (e : Tack.Edge A₁ B₁ d i i') (f : Tack.Edge A₁ B₁ d j j')
    (r : ∀ l,Tack.Edge A₁ B₁ d i l→l=i') (v : ∀ l,Tack.Edge A₁ B₁ d j l→l=j') :
    m i'=m j' := by
  obtain ⟨_,g⟩ := separate_mark p q (seen p ⟨i,i',e⟩)
  have h := g i
  have w := g j
  rw [single p e r,s,t] at h
  rw [single p f v] at w
  have c : Tack.span A₁ B₁ i i'=Tack.span A₁ B₁ j j' := by
    unfold Tack.span
    rw [←sq_abs (A₁ i'-A₁ i),e.rev.scale,s,t,←f.rev.scale,sq_abs]
  rw [c,←w] at h
  exact mul_right_cancel₀ (pow_ne_zero 3 (inv_ne_zero f.span_pos.ne'))
    (mul_right_cancel₀ (sub_ne_zero.mpr f.1.symm) h)

end Loom
