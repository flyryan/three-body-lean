module

public import Sail.Gravity
public import Horizon.Expect

@[expose] public section
noncomputable section
namespace Sail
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def pairs (u : Row ι ℝ) (i j : ι) : V ℝ := u j-u i
def chart (m : ι → ℝ) (u : Row ι ℝ) (i j : ι) : Profile :=
  profile (pairs u i j) (pairs (force m u) i j)
def predicted (m : ι → ℝ) (u : Row ι ℝ) : ι → ι → ps :=
  fun i j => pc (grav m u i j)*invr (chart m u i j)^3
def inferred (m : ι → ℝ) (u : Row ι ℝ) : ι → ι → ps :=
  fun i j => -3*pc (grav m u i j)*first (chart m u i j)*invr (chart m u i j)^5

lemma vector (s : Separate m I q v u) (i : ι) :
    Leads (fun t => atScale q t i) (ribbon (u i) (force m u i)) := by
  intro j
  simpa only [ribbon,Pi.sub_apply,constV,Pi.smul_apply,smul_eq_mul,mul_comm px] using s.lead i j

lemma pair_signal (s : Separate m I q v u) (i j : ι) :
    Leads (fun t => atScale q t j-atScale q t i)
      (ribbon (Sail.pairs u i j) (Sail.pairs (force m u) i j)) := by
  have z := (vector s j).offset (vector s i)
  convert z using 1
  funext k
  simp [Sail.pairs,ribbon,constV]
  ring

lemma rates (s : Separate m I q v u) (i j : ι) :
    Leads (fun t => v t j-v t i) (constV (Sail.pairs u i j)) := by
  intro k
  simpa only [Pi.sub_apply,Sail.pairs,constV,←map_sub] using (s.speed j k).sub (s.speed i k)

lemma expect (s : Separate m I q v u) (i j : ι) :
    Branch (chart m u i j) (denom (chart m u i j)) (invr (chart m u i j)) ∧
    Head (fun t => (len (atScale q t j-atScale q t i))⁻¹)
      (pc (len (u j-u i))⁻¹ * invr (chart m u i j)) := by
  by_cases e : j=i
  · subst j
    have z : chart m u i i=0 := by simp [chart,Sail.pairs,profile]
    rw [z]
    refine ⟨profile_zero,?_⟩
    have d : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa only [sub_self,d,inv_zero,map_zero,zero_mul] using head_const 0
  exact norm_branch (pair_signal s i j) (sub_ne_zero.mpr (s.away j i e))

lemma predict (s : Separate m I q v u) :
    ∀ i j,Head (fun t=>grav m (atScale q t) i j) (predicted m u i j) := by
  intro i j
  have a := (head_const (m j)).mul ((expect s i j).2.pow 3)
  unfold predicted grav
  rw [map_mul,map_pow]
  convert a using 1
  ring

lemma infer (s : Separate m I q v u) :
    ∀ i j,Head (fun t=>rate m (atScale q t) (v t) i j) (inferred m u i j) := by
  intro i j
  by_cases e : j=i
  · subst j
    have d : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa [rate,inferred,grav,d] using head_const 0
  have a := ((head_const (-3*m j)).mul ((rates s i j).dot (pair_signal s i j))).mul
    ((expect s i j).2.pow 5)
  rw [ribbon_again (x:=Sail.pairs u i j) (a:=Sail.pairs (force m u) i j) (sub_ne_zero.mpr (s.away j i e))] at a
  rw [←chart] at a
  simp only [Sail.pairs,←len_sq,map_mul,map_neg,map_ofNat,map_pow] at a
  simp only [rate,inferred,grav,map_mul,map_pow]
  convert a using 1
  have z := congrArg pc (mul_inv_cancel₀ (len_pos (sub_ne_zero.mpr (s.away j i e))).ne')
  rw [map_mul,map_one] at z
  linear_combination 3*pc (m j)*first (chart m u i j)*invr (chart m u i j)^5*
    (pc (len (u j-u i))⁻¹)^3*(pc (len (u j-u i))*pc (len (u j-u i))⁻¹+1)*z

end Sail
