module

public import Bank.Notes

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

def drip (n : ℕ) (f : ps) : ps :=
  PowerSeries.mk fun i=>atₚ i f/(((n:ℝ)+i)*(n+1+i))

lemma drip_sum (n : ℕ) (f w : ps) : drip n (f+w)=drip n f+drip n w := by
  ext i
  simp only [drip,map_add,PowerSeries.coeff_mk,add_div]

lemma drip_scale (n : ℕ) (f : ps) (r : ℝ) : drip n (f*pc r)=drip n f*pc r := by
  ext i
  simp only [drip,PowerSeries.coeff_mul_C,PowerSeries.coeff_mk]
  ring

lemma recover (n : ℕ) (f : ps) (p : 0<n) : drip n (op n (op (n+1) f))=f := by
  ext i
  simp only [drip,PowerSeries.coeff_mk,Pier.D_coeff,Nat.cast_add,Nat.cast_one]
  field_simp

lemma recover0 (f : ps) : drip 0 (op 0 (op 1 f))=f-pc (atₚ 0 f) := by
  ext i
  simp only [drip,PowerSeries.coeff_mk,Pier.D_coeff,Nat.cast_zero,Nat.cast_one,map_sub,
    PowerSeries.coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    simp
    field_simp

lemma op_right (n : ℕ) (f : ps) (r : ℝ) : op n (f*pc r)=op n f*pc r := by
  rw [mul_comm f,op_C,mul_comm]

lemma δ_right (f : ps) (r : ℝ) : δ (f*pc r)=δ f*pc r := by
  rw [mul_comm f,δC,mul_comm]

lemma first_step (l : Field m u b x y z k a P₀ B₀ C K)
    (w : Rate m u X ν₁) (v : Wave X (layer A₁ 0) f)
    (t : ∀ i, SpeedLaw n₀ (A₁ i) (pull m K A₁ i)) :
    ∃ f₁,∀ i j,op n₀ (op (n₀+1) (layer A₁ 1 i-layer A₁ 1 j))=f₁*pc (X i-X j) := by
  let v₁ := f * ∑ g∈bins m u,invr g^3*pc (ν₁ g)
  refine ⟨v₁+op (n₀+1) (δ f),fun i j=>?_⟩
  have e (i : ι) : atₑ 0 (pull m K A₁ i)=v₁*pc (X i) :=
    congrFun ((pull0 m K A₁).trans (base_value l w v)) i
  have g : δ (atₑ 0 (A₁ i))-δ (atₑ 0 (A₁ j))=δ f*pc (X i-X j) := by
    rw [←map_sub,←δ_right]
    exact congrArg δ (v i j)
  rw [layer,layer,Pier.sub,Pier.sub,(t i).first,(t j).first,e i,e j,
    add_sub_add_comm,←Pier.sub,g,op_right,map_sub]
  ring

lemma horizontal_step (l : Field m u b x y z k a P₀ B₀ C K)
    (w : Rate m u X ν₁) (v : Wave X (layer A₁ 0) f)
    (t : ∀ i, SpeedLaw 0 (A₁ i) (pull m K A₁ i))
    (e : ∀ i,atₚ 0 (layer A₁ 1 i)=T i) :
    ∃ f₁,∀ i j,layer A₁ 1 i-layer A₁ 1 j=f₁*pc (X i-X j)+pc (T i-T j) := by
  obtain ⟨f₁,a⟩ := first_step l w v t
  refine ⟨drip 0 f₁,fun i j=>?_⟩
  have h := congrArg (drip 0) (a i j)
  rw [recover0,map_sub,e i,e j,drip_scale] at h
  exact sub_eq_iff_eq_add.mp h

lemma vertical_step (l : Field m u b x y z k a P₀ B₀ C K) (w : Rate m u AY ν₁) :
    ∃ f₁,Wave AY (layer C 1) f₁ := by
  obtain ⟨f₁,a⟩ := first_step l w l.z0 l.zlaw
  refine ⟨drip 1 f₁,fun i j=>?_⟩
  have h := congrArg (drip 1) (a i j)
  rw [recover _ _ (by decide),drip_scale] at h
  exact h

end Bank
