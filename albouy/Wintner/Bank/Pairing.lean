module

public import Bank.Mixed

@[expose] public section
noncomputable section
namespace Bank
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {s : ℝ}
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray

def liftR (X : ι→ℝ) (i : ι) : ps := pc (X i)
def layer (C : ι→bk) (n : ℕ) (i : ι) : ps := atₑ n (C i)
def weigh (m X : ι→ℝ) (C : ι→bk) : bk := ∑ i, bc (pc (m i*X i))*C i
def testR (m X : ι→ℝ) (E : ι→ps) : ps := ∑ i, pc (m i*X i)*E i

lemma weigh_coeff (m X : ι→ℝ) (C : ι→bk) (n : ℕ) :
    atₑ n (weigh m X C) = testR m X (layer C n) := by
  simp only [weigh,testR,layer,map_sum,PowerSeries.coeff_C_mul]

lemma testR_add (m X : ι→ℝ) (E F : ι→ps) :
    testR m X (E+F)=testR m X E+testR m X F := by
  simp only [testR,Pi.add_apply,mul_add,sum_add_distrib]

lemma testR_mul (m X : ι→ℝ) (E : ι→ps) (f : ps) :
    testR m X (f • E)=f*testR m X E := by
  simp only [testR,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

lemma testR_lift (m X T : ι→ℝ) :
    testR m X (liftR T)=pc (link m X T) := by
  simp only [testR,liftR,link,map_sum,map_mul]

lemma testR_sum {α : Type} (m X : ι→ℝ) (B : α→ι→ps) (s : Finset α) :
    testR m X (∑ h∈s,B h)=∑ h∈s,testR m X (B h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [testR]
  | insert i s hi ih => rw [sum_insert hi,testR_add,ih,sum_insert hi]

lemma testR_diff (p : ∑ i,m i*X i=0) (o : ι) (F : ι→ps) :
    testR m X F=∑ i,pc (m i*X i)*(F i-F o) := by
  simp only [mul_sub,sum_sub_distrib,←sum_mul,←map_sum,p,map_zero,zero_mul,sub_zero,testR]

def Wave (X : ι→ℝ) (E : ι→ps) (f : ps) := ∀ i j,E i-E j=f*pc (X i-X j)

def Split (X Y : ι→ℝ) (E : ι→ps) (f w : ps) :=
  ∀ i j,E i-E j=f*pc (X i-X j)+w*pc (Y i-Y j)

lemma testR_congr (p : ∑ i,m i*X i=0) (o : ι)
    (h : ∀ i j,E i-E j=F₀ i-F₀ j) : testR m X E=testR m X F₀ := by
  simp only [testR_diff p o,h]

lemma Wave.test (u : Wave Y E f) (p : ∑ i,m i*X i=0) (o : ι) :
    testR m X E=f*pc (link m X Y) := by
  rw [←testR_lift,←testR_mul]
  exact testR_congr p o (by intro i j; simp [u i j,liftR,mul_sub])

lemma Split.test (u : Split Y Z E f w) (p : ∑ i,m i*X i=0) (o : ι) :
    testR m X E=f*pc (link m X Y)+w*pc (link m X Z) := by
  rw [←testR_lift,←testR_mul,←testR_lift,←testR_mul,←testR_add]
  apply testR_congr p o
  intro i j
  simp only [u i j,liftR,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_sub]
  ring

end Bank
