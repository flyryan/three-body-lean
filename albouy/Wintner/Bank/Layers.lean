module

public import Bank.Integrate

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

def Stray (X T : ι→ℝ) (E : ι→ps) (f : ps) :=
  ∀ i j,E i-E j=f*pc (X i-X j)+pc (T i-T j)

lemma Stray.test (u : Stray Y T E f) (p : ∑ i,m i*X i=0) (o : ι) :
    testR m X E=f*pc (link m X Y)+pc (link m X T) := by
  have e : Split Y T E f 1 := fun i j=>by rw [u i j,one_mul]
  rw [e.test p o,one_mul]

omit [Fintype ι] in
lemma Split.alone (u : Split Y T E 0 f) : Wave T E f :=
  fun i j=>by rw [u i j,zero_mul,zero_add]

lemma leadX (l : Field m u b x y z k a P₀ B₀ C K)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) (w : Rate m u AX ν₁) :
    ∃ f, Stray AX TY (layer P₀ 1) f := by
  obtain ⟨f,e⟩ := horizontal_step l w l.x0 l.xlaw l.x1
  refine ⟨f+pc ρ,fun i j=>?_⟩
  have h : angle b x i-angle b x j=
      ρ*(AX i-AX j)+β*(AY i-AY j)+(Z i-Z j) := by
    have h := o.P i j
    simp only [Pi.sub_apply] at h
    linear_combination h
  rw [e i j,h]
  simp only [map_mul,map_add,map_sub,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma leadY (l : Field m u b x y z k a P₀ B₀ C K)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) (w : Rate m u AY ν₂) :
    ∃ f,Split AX AY (layer B₀ 1) (pc γ) f := by
  obtain ⟨f,e⟩ := horizontal_step l w l.y0 l.ylaw l.y1
  refine ⟨f+pc η,fun i j=>?_⟩
  rw [e i j,o.B' i j]
  simp only [map_add,map_mul]
  ring

omit [Fintype ι] in
lemma lift_wave (X : ι→ℝ) : Wave X (liftR X) 1 := by
  intro i j
  rw [liftR,liftR,map_sub,one_mul]

lemma split_drive (m : ι→ℝ) (M : ι→ι→ps) (e : Split X Y E f w) :
    drive m M E=f • drive m M (liftR X)+w • drive m M (liftR Y) := by
  funext i
  simp only [drive,sheet,e _ _,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,liftR,map_sub,
    ←sum_add_distrib]
  exact sum_congr rfl fun _ _=>by ring

lemma basis0 (l : Field m u b x y z k a P₀ B₀ C K) (w : Rate m u X ν₁) :
    drive m (kernelR K 0) (liftR X)=(∑ g∈bins m u,invr g^3*pc (ν₁ g)) • liftR X := by
  rw [base_value l w (lift_wave _),one_mul]

end Bank
