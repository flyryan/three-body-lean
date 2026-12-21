module

public import LineBridge.Clock

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label→ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {u b : Four.Row Label ℝ}
  {I : Set ℝ} {o : Label} {x y z : Tilt.V ℝ} {α β γ μ ν : ℝ} {σ : Equiv.Perm Label}
  {D η δ p t ρ ζ : ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))

open EqualStep LineJet
variable {R : Label→Label→ps} {A : Four.Row Label ps}

def reorder (σ : Equiv.Perm Label) (R : Label→Label→ps) (i j : Label) :=
  R (σ i) (σ j)

lemma pull_reorder (m : Label→ℝ) (R : Label→Label→ps) (H : Label→ps) (i : Label) :
    EqualStep.pull (m ∘ σ) (reorder σ R) (H ∘ σ) i=EqualStep.pull m R H (σ i) :=
  Equiv.sum_comp σ (fun j=>pc (m j)*R (σ i) j*(H j-H (σ i)))

lemma permute {H : Label→ps} {x y : Label→ℝ}
    (g : Table m (σ 0) ν R x y H) :
    Table (m ∘ σ) 0 ν (reorder σ R) (x ∘ σ) (y ∘ σ) (H ∘ σ) := by
  refine ⟨fun i=>g.start _,fun i=>g.offset _,?_⟩
  intro i n q
  rw [pull_reorder,pull_reorder]
  exact g.impulse _ _ q

def scaled (σ : Equiv.Perm Label) (D ζ ρ γ : ℝ) (x y z : Tilt.V ℝ) (A : Four.Row Label ps)
    (r : Slot) :=
  magnify ρ (unit D ζ ρ γ r) (project A (direction x y z r)) ∘ σ

def strength (D ρ η : ℝ) := ρ*η/|D|^3

variable (e : Alignment u b o x y z α β γ)
  (d : Units (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V D t ν η δ)

include d in
lemma scaled_masses (ρ : ℝ) :
    (fun j=>ρ*m j/|D|^3) ∘ σ=(fun i=>strength D ρ η*mass U V i) := by
  funext i
  change ρ*((m ∘ σ) i)/|D|^3=_
  rw [d.weights,strength]
  ring

include d in
lemma scaled_rate (ρ : ℝ) :
    ρ*ν=strength D ρ η*atPoint U V Pencil.l/2 := by
  rw [strength,abs_of_pos d.d,div_mul_eq_mul_div,mul_assoc, d.law]
  field_simp [d.d.ne']

include d e in
lemma scaled_table (hc : Central m I Q V₀ u b ν)
    (f : Records (reading ν (clock ν α β t) Q (σ 0)) A)
    (v : Radii (reading ν (clock ν α β t) Q (σ 0)) R)
    (k : ρ*ζ*δ=1) (r : Slot) :
    Table (fun i=>strength D ρ η*mass U V i) 0
      (strength D ρ η*atPoint U V Pencil.l/2)
      (reorder σ (red ρ (|D|^3) R)) (initial U V r) (speed U V (β/ζ) (t/δ) r)
      (scaled σ D ζ ρ γ x y z A r) := by
  have t₀:=hc.columns (σ 0) (clock ν α β t) f v (direction x y z r)
  have p:=permute (t₀.resized (pow_ne_zero 3 (abs_ne_zero.mpr d.d.ne')) ρ (unit D ζ ρ γ r))
  rw [scaled_rate d,scaled_masses d,show ((fun i=>unit D ζ ρ γ r*axis u (σ 0)
    (direction x y z r) i) ∘ σ)=initial U V r from funext (units_start e d r),
    show ((fun i=>unit D ζ ρ γ r * (ρ * shiftTerm ν (clock ν α β t) u b (σ 0)
      (direction x y z r) i)) ∘ σ)=speed U V (β/ζ) (t/δ) r from funext (units_speed e d k r)] at p
  exact p

end LineBridge
