module

public import Bank.Crossed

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
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

lemma opR_flip (e : even P) (m Z : ι→ℝ) (F : ι→ps) :
    testR m Z (opR m P F)=testR m (flow m P Z) F := by
  have l : ∑ i,∑ j, pc (m i*Z i)*(pc (m j)*pc (P i j)*F j)=
      ∑ i, ∑ j,pc (m i)*pc (m j*P i j*Z j)*F i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    simp only [e j i,map_mul]
    ring
  have k : ∑ i,∑ j, pc (m i*Z i)*(pc (m j)*pc (P i j)*F i)=
      ∑ i, ∑ j,pc (m i)*pc (m j*P i j*Z i)*F i := by
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    simp only [map_mul]
    ring
  simp only [opR,drive,sheet,testR,flow,mul_sum,mul_sub,map_sum,map_sub,sum_mul,sub_mul,
    sum_sub_distrib]
  simp only [map_mul]
  simp only [map_mul] at l k
  rw [l,k]

lemma opR_value (m X : ι→ℝ) (P : ι→ι→ℝ) :
    opR m P (liftR X)=liftR (flow m P X) := by
  funext i
  simp only [opR,drive,sheet,flow,liftR,map_sum,map_mul,map_sub]

lemma opR_inside (w : Inside X Y E) (p : axial X (flow m P X))
    (r : axial Y (flow m P Y)) : Inside X Y (opR m P E) := by
  obtain ⟨f,w,t⟩ := w
  obtain ⟨u,h⟩ := p
  obtain ⟨v,g⟩ := r
  have a : opR m P E=f • liftR (flow m P X)+w • liftR (flow m P Y) := by
    rw [←opR_value,←opR_value]
    exact split_drive _ _ t
  rw [a]
  have l : liftR (flow m P X)=pc u • liftR X := by
    funext i
    simp only [liftR,h,map_mul,Pi.smul_apply,smul_eq_mul]
  have m : liftR (flow m P Y)=pc v • liftR Y := by
    funext i
    simp only [liftR,g,map_mul,Pi.smul_apply,smul_eq_mul]
  rw [l,m,smul_smul,smul_smul]
  exact from_base _ _ _ _

lemma dotted {P : ι→ι→ℝ} (r : even P) (q : flow m P Z=0) (T : ι→ℝ) :
    link m Z (flow m P T)=0 := by
  rw [Loom.symmetry r,q]
  simp [link]

lemma vanished (r : even P) (q : flow m P Z=0) (E : ι→ps) : testR m Z (opR m P E)=0 := by
  rw [opR_flip r,q]
  simp [testR]

end Bank
