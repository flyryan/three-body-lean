module

public import Keel.Blocks

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

variable (p : Frame m (site m u x) (site m u y) Z L)
variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include p u₀

lemma evenX (j : proj m B₁ x b=0) (i k : Label) :
    (b (τ i)-b (τ k)) ⬝ᵥ x=polarity o*((b i-b k) ⬝ᵥ x) := by
  rw [proj,coeff,div_eq_zero_iff] at j
  have s := u₀.warp.even (level m (angle b x)) (at_mean p.mass _ 0)
    ((dot_mid p.zeroY _).trans (j.resolve_right p.positiveY.ne'))
  rw [sub_dotProduct,sub_dotProduct]
  change angle b x (τ i)-angle b x (τ k)=polarity o*(angle b x i-angle b x k)
  rw [←Ridge.diff m _ (τ i),←Ridge.diff m _ i,s,s,mul_sub]

omit p in
lemma odd (w : V ℝ) (e : ∃ c : ℝ, ∀ i j, angle b w i-angle b w j=c*(B₁ i-B₁ j))
    (i k : Label) :
    (b (τ i)-b (τ k)) ⬝ᵥ w= -polarity o*((b i-b k) ⬝ᵥ w) := by
  obtain ⟨c,h⟩ := e
  rw [sub_dotProduct,sub_dotProduct]
  change angle b w (τ i)-angle b w (τ k)= -polarity o*(angle b w i-angle b w k)
  rw [h,h,u₀.warp.flip,u₀.warp.flip,mul_sub,←mul_sub]
  ring

lemma linked (j : proj m B₁ x b=0) (l : proj m A₁ y b=0) : Linked τ x o b := by
  have d := u₀.deck
  have h : ∃ c : ℝ, ∀ i j,angle b y i-angle b y j=c*(B₁ i-B₁ j) := by
    refine ⟨coeff m B₁ (angle b y),fun i k=>?_⟩
    rw [p.split,show coeff m A₁ (angle b y)=0 from l,p.lacks u₀.inside,
      zero_mul,zero_mul,zero_add,add_zero]
  have f : ∃ c : ℝ, ∀ i j,angle b z i-angle b z j=c*(B₁ i-B₁ j) :=
    ⟨1,fun i j=>by rw [one_mul,site,Ridge.diff];exact d.tilt i j⟩
  intro i k
  rw [space d (b i-b k),space d (move _ _ _),alone d.norm, collective d.xy,
    collective d.xz,evenX p u₀ j,odd u₀ y h,odd u₀ z f]
  simp only [←mul_assoc,neg_mul_neg,polarity_sq,one_mul]

end Keel
