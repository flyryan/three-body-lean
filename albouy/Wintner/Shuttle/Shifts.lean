module

public import Shuttle.Reflect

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

def Align (X Y : Label→ℝ) (r : ℝ) :=
  ∀ i j, X i-X j=r*(Y i-Y j)

variable (p : Wake.Deck m u b L x y z k a) (w : Warp m (site m u y) τ o)
include p w

lemma horizontal :
    ∃ r,Align (angle (b-alter τ x o b) x) (angle u y) r := by
  obtain ⟨r,h⟩ := w.shift (around p) (angle b x)
  refine ⟨r,fun i j=>?_⟩
  rw [step_move _ _ _ _ _ (alone p.norm o),h,site,diff]

lemma lateral {q' v' : ℝ→Row Label ℝ}
    (d : Shadow.Duo m I q v q' v' u b (alter τ x o b)) :
    ∃ s,Align (angle (b-alter τ x o b) y) (angle u x) s :=
  w.symmetric (around p) (inside p d (height p w)) (trans x y b τ o p.xy w.turn)

lemma identify (h : Align (angle (b-alter τ x o b) x) (angle u y) 0)
    (t : Align (angle (b-alter τ x o b) y) (angle u x) 0) : Linked τ x o b := by
  apply Four.of_image (z:=Horizon.shift τ x o b)
  change b=alter τ x o b
  have j : (b-alter τ x o b) 0=0 := by
    simp only [Pi.sub_apply,alter,Four.image,Horizon.shift,sub_add_cancel,sub_self]
  rw [←sub_eq_zero]
  funext i
  have l : (b-alter τ x o b) i ⬝ᵥ z=0 := by
    rw [Pi.sub_apply,sub_dotProduct,height p w,sub_self]
  have u₁ := h i 0
  have v₁ := t i 0
  simp only [angle,j,zero_dotProduct,sub_zero,zero_mul] at u₁ v₁
  rw [p.axes _ l,v₁,u₁,zero_smul,zero_smul,zero_add]
  rfl

end Shuttle
