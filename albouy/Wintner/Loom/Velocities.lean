module

public import Loom.Answer

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

def Pattern (m : Label→ℝ) (u : Row Label ℝ) :=
  ∃ σ e x, Choice σ e ∧ (∀ i,m (σ i)=m i) ∧ x ⬝ᵥ x=1 ∧ Linked σ x e u

lemma from_limit (p : Wake.Deck m u b L x y z k a)
    (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (d : ¬Chords.LocalAffine I q) :
    Pattern m u := by
  obtain ⟨σ,e,h,r,A,B,_⟩ := limiting p s l f d
  refine ⟨σ,e,x,h,r,p.norm,fun i j=>?_⟩
  have d₁ : (u (σ i)-u (σ j)) ⬝ᵥ x=polarity e*((u i-u j) ⬝ᵥ x) := by
    have w : A₁ (σ i)-A₁ (σ j)=polarity e*(A₁ i-A₁ j) := by rw [A,A,mul_sub]
    simp only [site,diff,angle] at w
    simpa only [sub_dotProduct] using w
  have d₂ : (u (σ i)-u (σ j)) ⬝ᵥ y= -polarity e*((u i-u j) ⬝ᵥ y) := by
    have w : B₁ (σ i)-B₁ (σ j)= -polarity e*(B₁ i-B₁ j) := by rw [B,B,mul_sub]
    simp only [site,diff,angle] at w
    simpa only [sub_dotProduct] using w
  refine (p.axes _ (p.flat i j)).trans (Eq.trans ?_ (p.axes _ ?_).symm)
  · rw [alone p.norm,collective p.xy,d₁,d₂,←mul_assoc,neg_mul_neg,
      ←mul_assoc,polarity_sq,one_mul,one_mul]
  rw [collective p.xz,p.flat,mul_zero]

lemma apart_axes (d : coordinates x y z) (c : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (f : Comb (angle u x) (angle u y) (angle (force m u) x) a 0)
    (p : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (g : Independent m u) : a≠k := by
  rintro rfl
  apply g
  refine ⟨a,fun i j=>?_⟩
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by
    simp only [sub_dotProduct,force,sum_dotProduct,smul_dotProduct,c,smul_zero,Finset.sum_const_zero,sub_self]
  have l := d (force m u j-force m u i) v
  have h := d (u j-u i) (c j i)
  have w := f j i
  have t := p j i
  simp only [angle,zero_mul,zero_add,add_zero,sub_dotProduct] at l h w t
  rw [l,w,t]
  rw [h,smul_add,smul_smul,smul_smul]

end Loom
