module

public import Bank.Pairing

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

variable {J₀ : bk}

structure SpeedLaw (h : ℕ) (F J₀ : bk) : Prop where
  first : op h (op (h+1) (atₑ 1 F))=atₑ 0 J₀+op (h+1) (δ (atₑ 0 F))
  next (n : ℕ) : op (n+1+h) (op (n+2+h) (atₑ (n+2) F))=
    atₑ (n+1) J₀+op (n+2+h) (δ (atₑ (n+1) F))-
    δ (δ (atₑ n F)-op (n+h) (atₑ (n+1) F))

lemma accelerate (l : Balance n₀ F H J₀) (u : δ (atₑ 0 H)=0) : SpeedLaw n₀ F J₀ := by
  have j (n : ℕ) : atₑ (n+1) H=δ (atₑ n F)-op (n+n₀) (atₑ (n+1) F) := by
    rw [Pier.D,l.first]
    abel
  have p (n : ℕ) : op (n+n₀) (op (n+1+n₀) (atₑ (n+1) F))=
      atₑ n J₀+op (n+1+n₀) (δ (atₑ n F))-δ (atₑ n H) := by
    have b : op (n+1+n₀) (atₑ (n+1) H)=δ (atₑ n H)-atₑ n J₀ := l.second n
    rw [j,Pier.sub,Pier.commute (n+1+n₀)] at b
    linear_combination -b
  constructor
  · simpa only [Nat.zero_add,Nat.add_comm 1 n₀,u,sub_zero] using p 0
  intro n
  rw [p (n+1),j n]

lemma op_C (n : ℕ) (a : ℝ) (f : ps) : op n (pc a*f)=pc a*op n f :=
  Pier.only n _ _ (by simp [tick])

lemma δC (a : ℝ) (f : ps) : δ (pc a*f)=pc a*δ f := by
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_C,mul_zero,add_zero]

lemma SpeedLaw.mul (l : SpeedLaw n₀ F J₀) (a : ℝ) :
    SpeedLaw n₀ (bc (pc a)*F) (bc (pc a)*J₀) := by
  constructor
  · simp only [PowerSeries.coeff_C_mul,op_C,δC,l.first,mul_add]
  intro i
  simp only [PowerSeries.coeff_C_mul,op_C,δC,l.next i,←mul_sub]
  ring

lemma SpeedLaw.add {A₁ B₁ : bk} (l : SpeedLaw n₀ F J₀) (r : SpeedLaw n₀ A₁ B₁) :
    SpeedLaw n₀ (F+A₁) (J₀+B₁) := by
  constructor
  · simp only [map_add,Pier.add,l.first,r.first]
    abel
  intro i
  simp only [map_add,map_sub,Pier.add,l.next i,r.next i]
  abel

lemma speed_sum {α : Type} (s : Finset α) (F J : α→bk) (p : ∀ i,SpeedLaw n₀ (F i) (J i)) :
    SpeedLaw n₀ (∑ i∈s,F i) (∑ i∈s,J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => constructor <;> simp [Pier.D,tick]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (p i).add ih

lemma speed_test (l : ∀ i,SpeedLaw n₀ (C i) (D i)) (m X : ι→ℝ) :
    SpeedLaw n₀ (weigh m X C) (weigh m X D) :=
  speed_sum _ _ _ fun i=>(l i).mul _

end Bank
