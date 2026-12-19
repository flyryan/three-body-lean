module

public import Shuttle.Warp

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

lemma Warp.symmetric (w : Warp m B₁ τ o) (t : Spot m A₁ B₁ L)
    (d : L.Holds Z) (e : ∀ i j,Z (τ i)-Z (τ j)=polarity o*(Z i-Z j)) :
    ∃ r,∀ i j,Z i-Z j = r*(angle u x i-angle u x j) := by
  obtain ⟨v,c,f⟩ := t.hX.join t.hY d t.base
  have ε := w.even A₁ t.zeroX ((link_comm _ _ _).trans t.normal)
  have h : c=0 := by
    obtain ⟨i,j,z⟩ := t.varied
    have p := e i j
    rw [f,f,ε,ε,w.flip,w.flip] at p
    have s : polarity o≠0 := by cases o <;> norm_num [polarity]
    apply mul_left_cancel₀ (mul_ne_zero s (sub_ne_zero.mpr z))
    linear_combination -p/2
  refine ⟨v,fun i j=>?_⟩
  rw [f,h,zero_mul,add_zero,site,diff]

lemma step_move (u : Row Label ℝ) (τ : Equiv.Perm Label) (x y : V ℝ)
    (o : Bool) {c : ℝ} (w : ∀ v,move x o v ⬝ᵥ y=c*(v ⬝ᵥ y)) (i j : Label) :
    angle (u-alter τ x o u) y i-angle (u-alter τ x o u) y j=
      (angle u y i-angle u y j)-c*(angle u y (τ i)-angle u y (τ j)) := by
  simp only [angle,Pi.sub_apply,alter,Four.image,sub_dotProduct,add_dotProduct,w]
  ring

lemma trans (x y : V ℝ) (u : Row Label ℝ) (τ : Equiv.Perm Label) (o : Bool)
    (r : x ⬝ᵥ y=0) (h : Choice τ o) (i j : Label) :
    angle (u-alter τ x o u) y (τ i)-angle (u-alter τ x o u) y (τ j)=
    polarity o*(angle (u-alter τ x o u) y i-angle (u-alter τ x o u) y j) := by
  rw [step_move _ _ _ _ _ (collective r o),step_move _ _ _ _ _ (collective r o),h.twice,h.twice]
  linear_combination -(angle u y (τ i)-angle u y (τ j))*polarity_sq o

end Shuttle
