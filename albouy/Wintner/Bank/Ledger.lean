module

public import Bank.Series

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
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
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
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}

/-- The weighted row total of an edge expression in one group. -/
def Yields (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) (P : ι→ι→ps) (F : ι→ps) :=
  ∀ i,F i =∑ j,if tag m u i j=g then pc (m j)*P i j else 0

def edgeR (M : ι→ι→ps) (E : ι→ps) (i j : ι) := M i j*(E j-E i)
def pure (P : ι→ι→ℝ) (E : ι→ps) (i j : ι) := pc (P i j)*(E j-E i)
def opR (m : ι→ℝ) (P : ι→ι→ℝ) (E : ι→ps) :=
  drive m (fun i j=>pc (P i j)) E
def prodR (P : ι→ι→ℝ) (X : ι→ℝ) (i j : ι) := pc (P i j*(X j-X i))

variable {M' : ι→ι→ps}

lemma Yields.both (s : Yields m u g M E) (t : Yields m u g M' F₀) :
    Yields m u g (M+M') (E+F₀) := by
  intro i
  simp only [Pi.add_apply,s i,t i,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by split_ifs <;> ring

lemma Yields.times (s : Yields m u g M E) (f : ps) :
    Yields m u g (f • M) (f • E) := by
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,s i,mul_sum]
  exact sum_congr rfl fun j _=>by split_ifs <;> ring

lemma Yields.congr (s : Yields m u g M E)
    (e : ∀ i j,tag m u i j=g → M' i j=M i j) (t : E=F₀) :
    Yields m u g M' F₀ := by
  intro i
  rw [←t,s i]
  exact sum_congr rfl fun j _=>by split_ifs with h <;> simp [*]

lemma yields_real (p : ∀ i j,tag m u i j≠g → P i j=0) (E : ι→ps) :
    Yields m u g (pure P E) (opR m P E) := by
  intro i
  apply sum_congr rfl
  intro j _
  by_cases h : tag m u i j=g
  · simp [pure,h,mul_assoc]
  simp [h,p _ _ h]

lemma yields_base (p : ∀ i j,tag m u i j≠g → P i j=0) (X : ι→ℝ) :
    Yields m u g (prodR P X) (liftR (flow m P X)) := by
  intro i
  simp only [liftR,flow,map_sum]
  refine sum_congr rfl fun j _=>?_
  by_cases h : tag m u i j=g
  · simp [h,prodR,mul_assoc]
  simp [h,p _ _ h]

lemma yield_all (m : ι→ℝ) (u : Row ι ℝ) (M : ι→ι→ps) (E : ι→ps)
    (F : Profile→ι→ps)
    (j : ∀ g∈bins m u,Yields m u g (edgeR M E) (F g)) :
    drive m M E=∑ g∈bins m u,F g := by
  funext i
  rw [Finset.sum_apply]
  have eq := sum_congr (s₁:=bins m u) rfl (fun g h=>j g h i)
  rw [eq,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem _ (tagged m u i j)]
  · simp [edgeR,mul_assoc]
  exact fun g _ h => by simp [Ne.symm h]

end Bank
