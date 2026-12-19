module

public import Lath.Pair

@[expose] public section
noncomputable section
namespace Lath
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

variable (p : Wake.Deck m u b L x y z k a) (w : Shuttle.Warp m (site m u y) τ o)
include p w

lemma mirror (i j : Label) : len (u (τ j)-u (τ i))=len (u j-u i) := by
  rw [Shuttle.motion p w j i,move_length]

lemma reflected (i j : Label) : tag m u (τ i) (τ j) = tag m u i j := by
  let d := Loom.around p
  have f := w.even A₁ d.zeroX ((link_comm _ _ _).trans d.normal)
  have v {i j : Label} : tag m u i j =
      signature a 0 0 k (A₁ j-A₁ i) (B₁ j-B₁ i) := by
    rw [p.classify];simp only [site,Ridge.diff]
  rw [v,v (i:=i) (j:=j),f,f,w.flip,w.flip,←mul_sub,←mul_sub]
  cases o <;> apply Prod.ext <;> simp [polarity,signature] <;> ring

omit p in
lemma anti (t : ∑ i,m i*T i=0) (q : link m B₁ T=0) (i j : Label) :
    tap m T B₁ (τ i,τ j) = -tap m T B₁ (i,j) := by
  simp only [tap,w.same,w.even T t q,w.flip]
  cases o <;> simp [polarity]
  <;> ring

lemma xy (h : Profile) : coeff m A₁ (rows m u h B₁) = 0 := by
  have c := Loom.around p
  rw [←Loom.piece,tapped m _ _ (stripe_even m u h)]
  have d := change m A₁ B₁ τ (fun e:Slot=>stripe m u h e.1 e.2)
  have s (i j : Label) : stripe m u h (τ i) (τ j)=stripe m u h i j := by
    rw [stripe,stripe,reflected p w,stone,stone,mirror p w]
  simp only [s,anti w c.zeroX ((link_comm _ _ _).trans c.normal),neg_mul,
    sum_neg_distrib] at d
  exact eq_zero_of_neg_eq d.symm

lemma off (s : Separate m I q v u) :
    Head (entry m A₁ B₁ q) 0 := by
  have h := entry_head s A₁ B₁
  rwa [sum_eq_zero (fun g _=>by rw [xy p w g,map_zero,mul_zero])] at h

end Lath
