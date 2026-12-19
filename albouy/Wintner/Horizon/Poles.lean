module

public import Horizon.Signal
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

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

/-- The normalized squared-length polynomial of a relative vector x
moving formally along minus the limiting acceleration a. -/
abbrev Profile := ℝ × ℝ
def profile (x a : V ℝ) : Profile :=
  (- (a ⬝ᵥ x) / (x ⬝ᵥ x), (a ⬝ᵥ a) / (x ⬝ᵥ x))
def first (g : Profile) : ps := 1 + pc g.1*px
def poly (g : Profile) : ps := 1 + 2*pc g.1*px + pc g.2*px^2

lemma ribbon_dot {x a : V ℝ} (e : x≠0) :
    ribbon x a ⬝ᵥ ribbon x a=pc (x ⬝ᵥ x)*poly (profile x a) := by
  have f : (x ⬝ᵥ x)*(- (a ⬝ᵥ x)/(x ⬝ᵥ x))= -(a ⬝ᵥ x) := by field_simp [(dot_pos e).ne']
  have g : (x ⬝ᵥ x)*(a ⬝ᵥ a/(x ⬝ᵥ x))=a ⬝ᵥ a := by field_simp [(dot_pos e).ne']
  have r := congrArg pc f
  have s := congrArg pc g
  rw [map_mul,map_neg] at r
  rw [map_mul] at s
  simp only [poly,profile,ribbon,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,const_dot,dotProduct_comm x a]
  linear_combination -2*px*r - px^2*s

lemma ribbon_again {x a : V ℝ} (e : x≠0) :
    constV x ⬝ᵥ ribbon x a=pc (x ⬝ᵥ x)*first (profile x a) := by
  have f : (x ⬝ᵥ x)*(- (a ⬝ᵥ x)/(x ⬝ᵥ x))= -(a ⬝ᵥ x) := by field_simp [(dot_pos e).ne']
  have r := congrArg pc f
  rw [map_mul,map_neg] at r
  simp only [first,profile,ribbon,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    const_dot,dotProduct_comm x a]
  linear_combination -px*r

structure Branch (g : Profile) (d r : ps) : Prop where
  square : d^2=poly g
  initial : PowerSeries.constantCoeff d=1
  inverse : d*r=1

lemma Branch.unique {g : Profile} {d r e s : ps} (a : Branch g d r) (b : Branch g e s) :
    d=e ∧ r=s := by
  have o := sq_eq_sq_iff_eq_or_eq_neg.mp (a.square.trans b.square.symm)
  have nd : d≠0 := by intro k;have w := a.initial;rw [k,map_zero] at w;exact zero_ne_one w
  have de : d=e := by
    refine o.resolve_right fun h => ?_
    have w := a.initial
    rw [h,map_neg,b.initial] at w
    norm_num at w
  exact ⟨de,mul_left_cancel₀ nd (a.inverse.trans (by rw [de,b.inverse]))⟩

def invr (g : Profile) : ps := by
  classical
  exact if e : ∃ r, ∃ d, Branch g d r then e.choose else 0

lemma Branch.chosen {g : Profile} {d r : ps} (a : Branch g d r) : invr g=r := by
  have h : ∃ s, ∃ e, Branch g e s := ⟨r,d,a⟩
  rw [invr,dite_eq_left h]
  exact (a.unique h.choose_spec.choose_spec).2.symm

lemma Branch.known {g : Profile} {d r : ps} (a : Branch g d r) : Branch g d (invr g) := by
  rw [a.chosen];exact a

def denom (g : Profile) : ps := poly g * invr g

lemma Branch.actual {g : Profile} {d r : ps} (a : Branch g d r) :
    Branch g (denom g) (invr g) := by
  rw [denom,a.chosen,←a.square,sq,mul_assoc,a.inverse,mul_one]
  exact a

end Horizon
