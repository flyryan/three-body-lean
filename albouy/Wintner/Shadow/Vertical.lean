module

public import Shadow.Intercept

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {τ : Equiv.Perm ι} (p : Crown.Frame m u b x y z k)
variable (a : Crown.Pairing m u x y k τ)

namespace Motion
variable (o : ι)
local notation "B" => mirrorOf τ x b o
local notation "D" => angle (b-B) x
include p a

lemma odd (i : ι) : D (τ i)= -D i := by
  simp only [angle,Pi.sub_apply,sub_dotProduct,horizontal p o,a.rev]
  ring

lemma pairing_y (d : Duo m I q v q' v' u b B) (i : ι) :
    angle (b-B) y i=0 := by
  have j (i : ι) : angle (b-B) y (τ i)=angle (b-B) y i := by
    simp only [angle,Pi.sub_apply,sub_dotProduct,vertical p o,a.rev]
    ring
  have g : angle (b-B) y o=0 := by
    simp only [angle,Pi.sub_apply,sub_dotProduct,vertical p o]
    ring
  obtain ⟨c,h⟩ := position_linear p d (first_match p a o)
  have v := h (τ i) (τ o)
  rw [j i,j o,show angle u y (τ i)-angle u y (τ o)= -(angle u y i-angle u y o) by rw [a.sign i o,neg_neg],mul_neg,g,sub_zero] at v
  have w := h i o
  rw [g,sub_zero] at w
  exact by linarith

lemma resolved (d : Duo m I q v q' v' u b B) (i : ι) :
    (b-B) i=D i • x := by
  rw [p.axes _ (show (b-B) i ⬝ᵥ z=0 by
    rw [Pi.sub_apply,sub_dotProduct,first_match p a o,sub_self])]
  rw [show (b-B) i ⬝ᵥ y=0 from pairing_y p a o d i,zero_smul,zero_add]
  rfl

lemma final_link (d : Duo m I q v q' v' u b B) (e : ∀ i,D i=0) :
    Linked τ x false b := by
  have g : b=B := by
    apply sub_eq_zero.mp
    funext i
    rw [resolved p a o d i,e i,zero_smul]
    rfl
  intro i j
  rw [congrFun g i,congrFun g j]
  dsimp only [mirrorOf,Four.image]
  rw [add_sub_add_left_eq_sub,move_sub]

end Motion

end Shadow
