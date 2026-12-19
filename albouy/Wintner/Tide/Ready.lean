module

public import Tide.Scaled

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
def Ready (R : Graph) (c : ℝ) (p : ℤ) (f : ps) := ∃ A, Scaled R c p f A
lemma Scaled.ready (u : Scaled R c p f A) : Ready R c p f := ⟨_,u⟩

namespace Ready

lemma dom (u : Ready R c p f) : Dom R f := u.choose_spec.dom
lemma bump (u : Ready R c p f) (e : p<q) : Scaled R c q f 0 :=
  u.choose_spec.bump e
lemma weaken (u : Ready R c p f) (e : p≤q) : Ready R c q f := by
  rcases e.eq_or_lt with rfl|h
  · exact u
  exact (u.bump h).ready

variable (d : Route b z R)
include d

lemma mul (u : Ready R c p f) (v : Ready R c q g) : Ready R c (p+q) (f*g) :=
  (u.choose_spec.mul d v.choose_spec).ready
lemma add (u : Ready R c p f) (v : Ready R c p g) : Ready R c p (f+g) :=
  (u.choose_spec.add d v.choose_spec).ready
lemma sub (u : Ready R c p f) (v : Ready R c p g) : Ready R c p (f-g) :=
  (u.choose_spec.sub d v.choose_spec).ready
lemma zero : Ready R c p 0 := (Scaled.zero d).ready
lemma cnst (x : ℝ) : Ready R c 0 (pc x) := (Scaled.lit d x).ready
lemma ind : Ready R c 0 px := (Scaled.ind d).ready
lemma one : Ready R c 0 1 := (Scaled.one d).ready
lemma nat (n : ℕ) : Ready R c 0 n := by simpa using (cnst (c:=c) d n)
lemma smul (u : Ready R c p f) (v : Ready R c 0 g) : Ready R c p (g*f) := by
  simpa only [zero_add] using v.mul d u
lemma pow (u : Ready R c p f) (n : ℕ) : Ready R c (n*p) (f^n) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact one d
  | succ n h => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact h.mul d u
lemma neg (u : Ready R c p f) : Ready R c p (-f) := by
  simpa only [zero_sub] using (zero d).sub d u
lemma lower (u : Scaled R c p f A) (e : A≠0) (v : Ready R c (p+q) (f*g)) (w : Dom R g) :
    Ready R c q g := by
  obtain ⟨y,h⟩ := v
  exact ⟨y/A,u.lower d e (by rw [mul_div_cancel₀ _ e];exact h) w⟩
lemma cut (e : b≠0) (v : Ready R c p (px*f)) : Ready R c p f :=
  lower d (Scaled.ind d) e (by rwa [zero_add]) (d.pull v.dom)

end Ready

end Tide
