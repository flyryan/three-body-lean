module

public import Bank.Change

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

def Inside (X Y : ι→ℝ) (E : ι→ps) := ∃ f w,Split X Y E f w

section
omit [Fintype ι]

lemma from_base (X Y : ι→ℝ) (f w : ps) :
    Inside X Y (f • liftR X+w • liftR Y) := by
  refine ⟨f,w,fun i j=>?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,liftR,smul_eq_mul,map_sub]
  ring

lemma Wave.below (d : Wave Y E f) (X : ι→ℝ) : Inside X Y E :=
  ⟨0,f,fun i j=>by rw [d i j,zero_mul,zero_add]⟩

lemma Inside.both (d : Inside X Y E) (a : Inside X Y F₀) : Inside X Y (E+F₀) := by
  obtain ⟨p,q,d⟩ := d
  obtain ⟨s,t,a⟩ := a
  refine ⟨p+s,q+t,fun i j=>?_⟩
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,d i j,a i j]
  ring

lemma Inside.times (d : Inside X Y E) (t : ps) : Inside X Y (t • E) := by
  obtain ⟨p,q,d⟩ := d
  refine ⟨t*p,t*q,fun i j=>?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sub,d i j]
  ring

end

lemma Inside.zero (d : Inside X Y E) (o : Drift m X Y Z) (i : ι) : testR m Z E=0 := by
  obtain ⟨p,q,d⟩ := d
  rw [d.test o.center i,link_comm _ Z X,link_comm _ Z Y,o.xzero,o.yzero]
  simp

lemma Inside.dg (l : Field m u b x y z k a P₀ B₀ C K) (d : Inside X Y E)
    (w₁ : Rate m u X ν₁) (w₂ : Rate m u Y ν₂) :
    Inside X Y (drive m (kernelR K 0) E) := by
  obtain ⟨p,q,d⟩ := d
  rw [split_drive _ _ d,basis0 l w₁,basis0 l w₂,smul_smul,smul_smul]
  exact from_base _ _ _ _

def first_x (a k β γ : ℝ) (ν : Profile→ℝ) (g : Profile) : ps :=
  (-3*invr g^5)*(edgePart a k β γ g)*pc (ν g)

lemma density (d : Deck m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX TY (layer P₀ 1) f) (v : Split AX AY (layer B₀ 1) (pc γ) w)
    (w₁ : Rate m u AX ν₁) (w₂ : Rate m u AY ν₂)
    (u₀ : ∀ g∈bins m u,flow m (Loom.N m u x y g) Z=0) :
    ∃ f₁ : ps,drive m (kernelR K 1) (liftR AY)=
      (∑ g∈bins m u,first_x a k β γ ν₁ g) • liftR AX + f₁ • liftR AY := by
  let p g := (-3*invr g^5)*(evenPart a k g f w)*pc (ν₂ g)
  refine ⟨∑ g∈bins m u,p g,?_⟩
  rw [sum_smul,sum_smul,←sum_add_distrib]
  exact yield_all _ _ _ _ _ fun g r=>yield1 d l h v w₁ w₂ r (u₀ _ r)

lemma first_drive (l : Field m u b x y z k a P₀ B₀ C K)
    (w₁ : Rate m u X ν₁) (w₂ : Rate m u Y ν₂)
    (e : Inside X Y (drive m (kernelR K 1) (liftR Y)))
    (v : Wave Y (layer A₁ 0) f) (j : Inside X Y (layer A₁ 1)) :
    Inside X Y (layer (pull m K A₁) 1) := by
  rw [pull1,drive_wave _ _ v]
  exact (j.dg l w₁ w₂).both (e.times _)

end Bank
