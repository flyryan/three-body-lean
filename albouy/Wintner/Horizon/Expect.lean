module

public import Horizon.Lengths

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

def pairs (u : Row Label ℝ) (i j : Label) : V ℝ := u j-u i
def chart (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) : Profile :=
  profile (pairs u i j) (pairs (force m u) i j)
def predicted (m : Label → ℝ) (u : Row Label ℝ) : Kernel ps :=
  fun i j => pc (grav m u i j)*invr (chart m u i j)^3
def inferred (m : Label → ℝ) (u : Row Label ℝ) : Kernel ps :=
  fun i j => -3*pc (grav m u i j)*first (chart m u i j)*invr (chart m u i j)^5

lemma Separate.vector (s : Separate m I q v u) (i : Label) :
    Leads (fun t => atScale q t i) (ribbon (u i) (force m u i)) := by
  intro j
  simpa only [ribbon,Pi.sub_apply,constV,Pi.smul_apply,smul_eq_mul,mul_comm px] using s.lead i j

lemma Separate.pairs (s : Separate m I q v u) (i j : Label) :
    Leads (fun t => atScale q t j-atScale q t i)
      (ribbon (Horizon.pairs u i j) (Horizon.pairs (force m u) i j)) := by
  have z := (s.vector j).offset (s.vector i)
  convert z using 1
  funext k
  simp [Horizon.pairs,ribbon,constV]
  ring

lemma Separate.rates (s : Separate m I q v u) (i j : Label) :
    Leads (fun t => v t j-v t i) (constV (Horizon.pairs u i j)) := by
  intro k
  simpa only [Pi.sub_apply,Horizon.pairs,constV,←map_sub] using (s.speed j k).sub (s.speed i k)

lemma Separate.expect (s : Separate m I q v u) (i j : Label) :
    Branch (chart m u i j) (denom (chart m u i j)) (invr (chart m u i j)) ∧
    Head (fun t => (len (atScale q t j-atScale q t i))⁻¹)
      (pc (len (u j-u i))⁻¹ * invr (chart m u i j)) := by
  by_cases e : j=i
  · subst j
    have z : chart m u i i=0 := by simp [chart,Horizon.pairs,profile]
    rw [z]
    refine ⟨profile_zero,?_⟩
    have d : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa only [sub_self,d,inv_zero,map_zero,zero_mul] using head_const 0
  exact norm_branch (s.pairs i j) (sub_ne_zero.mpr (s.away j i e))

lemma Separate.predict (s : Separate m I q v u) :
    Tracks (fun t => grav m (atScale q t)) (predicted m u) := by
  intro i j
  have a := (head_const (m j)).mul ((s.expect i j).2.pow 3)
  unfold predicted grav
  rw [map_mul,map_pow]
  convert a using 1
  ring

lemma Separate.infer (s : Separate m I q v u) :
    Tracks (fun t => rate m (atScale q t) (v t)) (inferred m u) := by
  intro i j
  by_cases e : j=i
  · subst j
    have d : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa [rate,inferred,grav,d] using head_const 0
  have a := ((head_const (-3*m j)).mul ((s.rates i j).dot (s.pairs i j))).mul
    ((s.expect i j).2.pow 5)
  rw [ribbon_again (x:=Horizon.pairs u i j) (a:=Horizon.pairs (force m u) i j) (sub_ne_zero.mpr (s.away j i e))] at a
  rw [←chart] at a
  simp only [Horizon.pairs,←len_sq,map_mul,map_neg,map_ofNat,map_pow] at a
  simp only [rate,inferred,grav,map_mul,map_pow]
  convert a using 1
  have z := congrArg pc (mul_inv_cancel₀ (len_pos (sub_ne_zero.mpr (s.away j i e))).ne')
  rw [map_mul,map_one] at z
  linear_combination 3*pc (m j)*first (chart m u i j)*invr (chart m u i j)^5*
    (pc (len (u j-u i))⁻¹)^3*(pc (len (u j-u i))*pc (len (u j-u i))⁻¹+1)*z

end Horizon
