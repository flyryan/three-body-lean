module

public import Bank.Motion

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

def pull (m : ι→ℝ) (K : ι→ι→bk) (C : ι→bk) := sheet (forceMatrix m K) C

omit [Fintype ι] in
lemma column_eq (A : Row ι bk) (x : V ℝ) (i : ι) :
    column A x i=∑ t, bc (pc (x t))*A i t :=
  dotProduct_comm _ _

lemma column_pull (m : ι→ℝ) (K : ι→ι→bk) (A : Row ι bk) (x : V ℝ) (i : ι) :
    pull m K (column A x) i=
      ∑ t,bc (pc (x t))*pull m K (fun j=> A j t) i := by
  simp only [pull,sheet,column_eq,←sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _=>sum_congr rfl fun j _=>?_
  ring

variable (s : Separate m I q v u) (l : Gives m q u b) (j : Chart q v Q W K)
include s j

lemma motion (i : ι) (x : V ℝ) : SpeedLaw 0 (column Q x i) (pull m K (column Q x) i) := by
  rw [column_eq,column_pull]
  apply speed_sum
  intro t
  exact (accelerate (j.balance s i t) (by rw [j.initialW s,PowerSeries.derivative_C])).mul _

lemma center0 (i : ι) (x : V ℝ) :
    atₑ 0 (column Q x i)=pc (angle u x i)-px*pc (angle (Four.force m u) x i) := by
  simp only [column_eq,map_sum,PowerSeries.coeff_C_mul,j.initialQ s,angle,dotProduct,
    map_mul,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _=>by ring

omit s in
include l in
lemma center1 (i : ι) (x : V ℝ) :
    atₚ 0 (atₑ 1 (column Q x i))=angle b x i := by
  simp only [column_eq,map_sum,PowerSeries.coeff_C_mul,datum j l,angle,dotProduct]
  exact sum_congr rfl fun _ _=>by ring

variable (d : Deck m u b L x y z k a)
include d

lemma flatX : Wave AX (layer (column Q x) 0) (R₀ a) := by
  intro i j'
  simp only [site,Ridge.diff,layer,center0 s j,Pier.ray]
  rw [show angle (Four.force m u) x i=angle (Four.force m u) x j'+a*(UX i-UX j') by
    have h := d.first i j'
    linear_combination h]
  simp only [map_mul,map_sub,map_add]
  ring

lemma flatY : Wave AY (layer (column Q y) 0) (R₀ k) := by
  intro i j'
  simp only [site,Ridge.diff,layer,center0 s j,Pier.ray]
  rw [show angle (Four.force m u) y i=angle (Four.force m u) y j'+k*(UY i-UY j') by
    have h := d.rate i j'
    linear_combination h]
  simp only [map_mul,map_sub,map_add]
  ring

variable (v₀ : ∀ i, u i ⬝ᵥ z=r) (c : NormalChart q v z r C D)
include v₀ c l

omit d in
lemma north (i : ι) : SpeedLaw 1 (C i) (pull m K C i) :=
  accelerate (c.balance s l v₀ j i) (by rw [(c.initial s l v₀ i).2,map_zero])

omit j in
lemma flatZ : Wave AY (layer C 0) 1 := by
  intro i j'
  simp only [site,Ridge.diff,layer,one_mul,(c.initial s l v₀ _).1]
  rw [←map_sub]
  exact congrArg pc (d.tilt i j')

end Bank
