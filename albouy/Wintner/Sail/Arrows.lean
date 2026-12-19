module

public import Sail.Interpolate

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def combine (x y : V ℝ) (u v : ℝ) := u • x+v • y

def repair (x y p f : V ℝ) (k : Idx) (r s : ℝ) :=
  len (combine x y r s)^3 * (len (combine p f r s))⁻¹^3 * combine p f r s k

lemma combine_scale (x y : V ℝ) (t r s : ℝ) :
    combine x y (t*r) (t*s)=t • combine x y r s := by
  rw [combine,combine,smul_add,smul_smul,smul_smul]

lemma repair_along (x y p f : V ℝ) (k : Idx) :
    along (repair x y p f k) := by
  intro t r s
  simp only [repair,combine_scale,scaled_len,Pi.smul_apply,smul_eq_mul,mul_inv_rev,mul_pow]
  by_cases h : t=0
  · simp [h]
  have w := inv_mul_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr h))
  rw [←inv_pow] at w
  linear_combination (len (combine x y r s)^3*(len (combine p f r s))⁻¹^3 *
    (t*combine p f r s k))*w

lemma represent (h : L.Holds X) (g : L.Holds Y)
    (e : area L.o L.a L.c X Y≠0) (f : L.res W=0) : Chords.Placed X Y W := by
  choose P Q s using fun i=>h.join g ((L.by_column W).mp f i) e
  exact ⟨P,Q,fun i j=>by
    funext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,s k i j]
    ring⟩

end Sail
