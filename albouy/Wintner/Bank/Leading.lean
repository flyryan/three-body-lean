module

public import Bank.VolumeLaw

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

lemma test_step (m X : ι→ℝ) (n : ℕ) (t : ∀ i,SpeedLaw n₀ (B₀ i) (A₁ i))
    (h : testR m X (layer B₀ n)=0) (k : testR m X (layer B₀ (n+1))=0) :
    op (n+1+n₀) (op (n+2+n₀) (testR m X (layer B₀ (n+2))))=
      testR m X (layer A₁ (n+1)) := by
  have e := (speed_test t m X).next n
  simpa only [weigh_coeff,h,k,Pier.D,tick,map_zero,mul_zero,add_zero,sub_zero] using e

lemma first_test (l : Field m u b x y z k a P₀ B₀ C K) (p : Spot m X Y L) (w : Rate m u Y ν₂)
    (t : ∀ i,SpeedLaw n₀ (A₁ i) (pull m K A₁ i))
    (v : Wave Y (layer A₁ 0) f) (j : Wave Y (layer A₁ 1) f₁) :
    op (0+1+n₀) (op (0+2+n₀) (testR m X (layer A₁ 2)))=
      f*testR m X (drive m (kernelR K 1) (liftR Y)) := by
  rw [test_step m X 0 t (by rw [v.test p.zeroX L.o,p.normal,map_zero,mul_zero])
    (by rw [j.test p.zeroX L.o,p.normal,map_zero,mul_zero])]
  rw [pull1,drive_wave _ _ v,base_value l w j,testR_add,testR_mul,testR_lift,p.normal,
    map_zero,mul_zero,zero_add,testR_mul]

lemma next_test (l : Field m u b x y z k a P₀ B₀ C K) (_p : Spot m X Y L)
    (o : Drift m X Y Z)
    (w₁ : Rate m u X ν₁) (w₂ : Rate m u Y ν₂)
    (e : Inside X Y (drive m (kernelR K 1) (liftR Y)))
    (t : ∀ i,SpeedLaw n₀ (A₁ i) (pull m K A₁ i))
    (v : Wave Y (layer A₁ 0) f) (j : Wave Y (layer A₁ 1) f₁)
    (u₀ : Inside X Y (layer A₁ 2)) :
    op (1+1+n₀) (op (1+2+n₀) (testR m Z (layer A₁ 3)))=
      f*testR m Z (drive m (kernelR K 2) (liftR Y)) := by
  rw [test_step m Z 1 t ((j.below X).zero o L.o) (u₀.zero o L.o)]
  rw [pull2,drive_wave _ _ v,drive_wave _ _ j,testR_add,
    ((u₀.dg l w₁ w₂).both (e.times _)).zero o L.o,zero_add,testR_mul]

def chooseX (m X Y : ι→ℝ) (K : ι→ι→bk) :=
  testR m X (drive m (kernelR K 1) (liftR Y))
def chooseZ (m Z Y : ι→ℝ) (K : ι→ι→bk) :=
  testR m Z (drive m (kernelR K 2) (liftR Y))

end Bank
