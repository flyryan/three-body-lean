module

public import LineGuard.Pose
public import LineGuard.Weigh

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {P L N : Label→ps} {J : Label→Label→ps}

lemma scaled_mass {U B : Label → ℝ} (h₀ : 0<m 0) (g : σ≠0)
    (h : Table m 0 ν J U B P) (ρ d : ℝ) :
    let s:=ρ*factor m/|σ|^3
    Table (fun i=>s*mass m i) 0 (s*rate m ν σ/2) (red ρ (|σ|^3) J) (fun i => d*U i)
      (fun i => d*(ρ*B i)) (magnify ρ d P) := by
  have z := pow_ne_zero 3 (abs_ne_zero.mpr g)
  have k := h.resized z ρ d
  have he : 0<factor m := by dsimp [factor];positivity
  have e : (fun j => ρ*m j/|σ|^3)=(fun i=>ρ*factor m/|σ|^3*mass m i) := by
    funext i
    dsimp only [mass]
    field_simp
  have f : ρ*ν=ρ*factor m/|σ|^3*rate m ν σ/2 := by
    unfold rate
    field_simp
  rw [e,f] at k
  exact k

lemma Graded.red (d : Graded u x σ j₂ j₃) (hc : Central m I q v u b ν)
    (e : Radii (reading ν c q 0) J) (ρ : ℝ) (i j : Label) :
    cf 0 (EqualStep.red ρ (|σ|^3) J i j)=(|(sites j₂ j₃) j-(sites j₂ j₃) i|)⁻¹^3 := by
  rw [EqualStep.red,magnify_co,hc.first e,d.length,mul_inv,mul_pow,pow_zero,one_mul,
    ←mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr d.ne)),one_mul]

structure Ledger (μ : Label→ℝ) (j₂ j₃ l s β δ t p w : ℝ) (J : Label→Label→ps) (P L N : Label→ps) : Prop where
  first : Table (fun i=>s*μ i) 0 (s*l/2) J (sites j₂ j₃) (fun i=>β*shape δ t i) P
  second : Table (fun i=>s*μ i) 0 (s*l/2) J (fun _=>0) (fun i=>p*(sites j₂ j₃) i+shape δ t i) L
  third : Table (fun i=>s*μ i) 0 (s*l/2) J (fun _=>0) (sites j₂ j₃) N
  start : ∀ i j, cf 0 (J i j)=(|(sites j₂ j₃) j-(sites j₂ j₃) i|)⁻¹^3
  law : ∀ i j, i≠j → J i j ^ 2 * metric w P L N i j ^ 3 = 1
  flat : tri (cut id P) (cut id L) (cut id N)=0

end LineGuard
