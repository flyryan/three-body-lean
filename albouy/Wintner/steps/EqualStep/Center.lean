module

public import EqualStep.Profile

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


def wt (s r : ℝ) (i : Label) := s*weights r i

lemma MassLaw.resized {U B : Label → ℝ} (a : MassLaw m ν σ A r) (g : σ≠0)
    (h : Table m 0 ν J U B P) (ρ d : ℝ) :
    let s:=ρ*A/|σ|^3
    Table (wt s r) 0 (s*radial r) (red ρ (|σ|^3) J) (fun i => d*U i)
      (fun i => d*(ρ*B i)) (magnify ρ d P) := by
  have z := pow_ne_zero 3 (abs_ne_zero.mpr g)
  have k := h.resized z ρ d
  have e : (fun j => ρ*m j/|σ|^3)=wt (ρ*A/|σ|^3) r := by
    funext i
    dsimp only [wt]
    rw [a.masses]
    ring
  have f : ρ*ν=ρ*A/|σ|^3*radial r := by
    rw [div_mul_eq_mul_div,mul_assoc,←a.gravity,←mul_assoc,mul_div_cancel_right₀ _ z]
  rw [e,f] at k
  exact k

lemma Step.red (d : Step u x σ) (hc : Central m I q v u b ν)
    (e : Radii (reading ν c q 0) J) (ρ : ℝ) (i j : Label) :
    cf 0 (EqualStep.red ρ (|σ|^3) J i j)=(|idx j-idx i|)⁻¹^3 := by
  rw [EqualStep.red,magnify_co,hc.first e,d.length,mul_inv,mul_pow,pow_zero,one_mul,
    ←mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr d.ne)),one_mul]

structure Script (r s β δ t p w : ℝ) (J : Label→Label→ps) (P L N : Label→ps) : Prop where
  first : Table (wt s r) 0 (s*radial r) J idx (fun i=>β*shape δ t i) P
  second : Table (wt s r) 0 (s*radial r) J (fun _=>0) (fun i=>p*idx i+shape δ t i) L
  third : Table (wt s r) 0 (s*radial r) J (fun _=>0) idx N
  start : ∀ i j, cf 0 (J i j)=(|idx j-idx i|)⁻¹^3
  law : ∀ i j, i≠j → J i j ^ 2 * metric w P L N i j ^ 3 = 1
  flat : tri (cut id P) (cut id L) (cut id N)=0

end EqualStep
