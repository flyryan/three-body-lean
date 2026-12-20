module

public import EqualStep.Center
public import EqualStep.Choice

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


lemma Tilted.script (hc : Central m I q v u b ν) (flat : ∀ᶠ t in atTop, leanOn (q t))
    (fr : Tilted u b x y z σ α β γ) (h : MassLaw m ν σ A r)
    (e : Offset (axis b 0 y) c p δ t) :
    let ρ:=σ/c
    ∃ J P L N, Script r (ρ*A/|σ|^3) β δ t p ((ρ*γ)^2) J P L N := by
  let k := date ν σ α β c p
  let ρ:=σ/c
  have g : ρ*γ≠0 := mul_ne_zero (div_ne_zero fr.ne e.nz) fr.positive.ne'
  obtain ⟨X,a⟩ := hc.collect 0 k
  obtain ⟨R,yR⟩ := hc.radii 0 k
  have plane := a.plane (reading_flat flat hc.pos 0 k) id x y z
  refine ⟨red ρ (|σ|^3) R,magnify ρ σ⁻¹ (project X x),
    magnify ρ σ⁻¹ (project X y),magnify ρ (σ⁻¹/(ρ*γ)) (project X z),
    ?_,?_,?_,fr.toStep.red hc yR ρ,
    fun i j d => metric_law ρ g fr.ne (hc.inverse a yR fr.orthogonal d),
    tri_scaled _ _ _ _ _ _ _ _ plane⟩
  · have t1 := h.resized fr.ne (hc.columns 0 k a yR x) (σ/c) σ⁻¹
    unfold k at t1
    rw [fr.axis_eq,fr.across e ν] at t1
    exact t1
  · have t2 := h.resized fr.ne (hc.columns 0 k a yR y) (σ/c) σ⁻¹
    rw [fr.sideways e ν k] at t2
    simpa only [fun i => (fr.initial i).1,mul_zero] using t2
  · have t3 := h.resized fr.ne (hc.columns 0 k a yR z) (σ/c) (σ⁻¹/(σ/c*γ))
    rw [fr.above e ν k] at t3
    simpa only [fun i => (fr.initial i).2,mul_zero] using t3

def Signature (r : ℝ) : Prop :=
  ∃ s β δ t p w, s≠0 ∧ Sector δ t ∧ 0<w ∧ ∃ J P L N, Script r s β δ t p w J P L N

theorem Central.reduction (hc : Central m I q v u b ν) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    ∃ σ A r, MassLaw m ν σ A r ∧ Signature r := by
  obtain ⟨x,y,z,σ,α,β,γ,fr⟩:=hc.tilted d flat np
  obtain ⟨c,p,δ,t,e⟩:=fr.basis
  have law:=fr.toStep.law hc
  have g:=div_ne_zero fr.ne e.nz
  exact ⟨σ,_,_,law,_,β,δ,t,p,_,div_ne_zero (mul_ne_zero g law.left.ne')
    (pow_ne_zero 3 (abs_ne_zero.mpr fr.ne)),e.form,sq_pos_of_ne_zero
      (mul_ne_zero g fr.positive.ne'),fr.script hc flat law e⟩

end EqualStep
