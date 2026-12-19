module

public import Crown.Matches

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
open scoped Classical
variable {a' j' : ι}
local notation "U" => angle u x
local notation "T" => tall m u y
local notation "Z'" => offset m u x k
local notation "list" => Hit (angle u x) (tall m u y) (offset m u x k)
variable {τ : Equiv.Perm ι} (p : Frame m u b x y z k)

omit [Fintype ι] in
lemma shadow (v z : V ℝ) (g : x ⬝ᵥ z=0) :
    move x false v ⬝ᵥ z= -(v ⬝ᵥ z) := by
  simp [move,mirror,sub_dotProduct,smul_dotProduct,g]

omit [Fintype ι] in
lemma even (v : V ℝ) (g : x ⬝ᵥ x=1) :
    move x false v ⬝ᵥ x= v ⬝ᵥ x := by
  change (-mirror x v) ⬝ᵥ x= v ⬝ᵥ x
  rw [neg_dotProduct,mirror,sub_dotProduct,smul_dotProduct,g,smul_eq_mul]
  ring

include p in
lemma Frame.unique {v w : V ℝ} (a : v ⬝ᵥ x=w ⬝ᵥ x)
    (e : v ⬝ᵥ y=w ⬝ᵥ y) (d : v ⬝ᵥ z=w ⬝ᵥ z) : v=w := by
  apply sub_eq_zero.mp
  exact (p.axes (v-w) (by rw [sub_dotProduct,d,sub_self])).trans
    (by rw [sub_dotProduct,e,sub_self,sub_dotProduct,a,sub_self,zero_smul,zero_smul,zero_add])

lemma Pairing.sign (a : Pairing m u x y k τ) (i j : ι) :
    angle u y i-angle u y j= -(angle u y (τ i)-angle u y (τ j)) := by
  have t : T i-T j= -(T (τ i)-T (τ j)) := by
    rw [(a.twin i).north,(a.twin j).north]
    ring
  unfold tall at t
  rwa [diff,diff] at t

include p in
lemma Pairing.link (a : Pairing m u x y k τ) : Linked τ x false u := by
  intro i j
  apply p.unique
  · rw [even _ p.norm,sub_dotProduct,sub_dotProduct]
    exact (congrArg₂ (·-·) (a.twin i).east (a.twin j).east).symm
  · rw [shadow _ _ p.xy,sub_dotProduct,sub_dotProduct]
    exact a.sign i j
  · rw [shadow _ _ p.xz,p.plane,p.plane,neg_zero]

end Crown
