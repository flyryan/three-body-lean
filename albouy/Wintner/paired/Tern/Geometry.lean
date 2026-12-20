module

public import Tern.Offsets

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
/-- Scalar product in the fixed orthonormal frame. -/
lemma expand (v:View Z W N) (X Y:V ℝ) :
    X ⬝ᵥ Y=(Z ⬝ᵥ X)*(Z ⬝ᵥ Y)+(W ⬝ᵥ X)*(W ⬝ᵥ Y)+(N ⬝ᵥ X)*(N ⬝ᵥ Y) := by
  have h:N ⬝ᵥ (X-(N ⬝ᵥ X) • N)=0:=by
    rw [dotProduct_sub,dotProduct_smul,v.up,smul_eq_mul,mul_one,sub_self]
  have t:=v.dot h Y
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm Z N,dotProduct_comm W N,v.norm,v.normal] at t
  rw [dotProduct_comm Y X,dotProduct_comm Y N] at t
  linear_combination t

def pr (Z:V ℝ) (x:ℝ→V ℝ) (s:ℝ):=Z ⬝ᵥ x s
def signed (c:ℝ) (f:ℝ→ℝ) (s:ℝ):=c*f s

lemma Zip.slip (p:Zip r₀ r₁ α β) (a:ℝ) (b:ℝ):
    Zip (fun s=>r₀ s+a*b/s) (fun s=>r₁ s+a*b/s) α β:=by
  simpa only [add_zero] using p.add (Zip.diag (Read.shift (Brine.fixed (a*b)).all))

lemma Zip.zeros (a:Bare r₀ 0) (b:Bare r₁ 0) (p:Bare y₀ 0) (q:Bare y₁ 0) :
    Zip (fun t=>r₀ t*y₀ t) (fun t=>r₁ t*y₁ t) 0 0:=by
  simpa only [zero_mul,mul_zero,add_zero] using (Zip.start a b).mul (Zip.start p q)

structure Pairing (x y:ℝ→V ℝ) (Z W N:V ℝ) (c:ℝ) (p q P Q:ps):Prop where
  sign : c^2=1
  a : Zip (pr Z x) (signed c (pr Z y)) p P
  b : Zip (pr W x) (signed (-c) (pr W y)) q Q
  n : Bare (pr N x) 0
  m : Bare (pr N y) 0

namespace Pairing

lemma length (s:Pairing x y Z W N c α β γ σ) (v:View Z W N) :
    Zip (fun t=>len (x t)^2) (fun t=>len (y t)^2)
      (α^2+β^2) (2*(α*γ+β*σ)):=by
  have h:= (s.a.square.add s.b.square).add (Zip.zeros s.n s.m s.n s.m)
  have b:=h.adjust (add_zero _) (show _=2*(α*γ+β*σ) by ring)
  refine b.same ?_ ?_
  · filter_upwards with t
    rw [len_sq,expand v]
    simp only [pr,sq]
  filter_upwards with t
  rw [len_sq,expand v]
  simp only [signed,pr,mul_pow,neg_sq,s.sign,one_mul]
  ring

end Pairing

end Tern
