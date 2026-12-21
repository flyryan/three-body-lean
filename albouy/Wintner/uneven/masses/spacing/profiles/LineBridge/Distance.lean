module

public import LineBridge.Rename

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

lemma comparison (h : ζ≠0) (i j : Label) :
    LineBridge.dist ((ρ*γ)^2) ((ζ⁻¹)^2) (scaled σ D ζ ρ γ x y z A) i j=
    metric ((ρ*γ)^2) (magnify ρ D⁻¹ (project A x)) (magnify ρ D⁻¹ (project A y))
      (magnify ρ (D⁻¹/(ρ*γ)) (project A z)) (σ i) (σ j) := by
  have eq : pc (ζ⁻¹)*pc (D⁻¹*ζ)=pc D⁻¹:=by
    rw [←map_mul,mul_comm (D⁻¹),←mul_assoc,inv_mul_cancel₀ h,one_mul]
  simp only [LineBridge.dist,metric,scaled,direction,unit,triple,Function.comp_apply,mag_sub]
  rw [map_pow,←mul_pow,←mul_assoc,eq]

variable (e : Alignment u b o x y z α β γ)
  (d : Units (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V D t ν η δ)

include e d

lemma scaled_first (hc : Central m I Q V₀ u b ν)
    (v : Radii (reading ν (clock ν α β t) Q (σ 0)) R)
    (i j : Label) :
    cf 0 (reorder σ (red ρ (|D|^3) R) i j)= (|X U V j-X U V i|⁻¹)^3 := by
  rw [reorder,red,magnify_co,hc.first v,gap_length e d,mul_inv,mul_pow,pow_zero,one_mul,
    ←mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr d.d.ne')),one_mul]

lemma scaled_inverse (hc : Central m I Q V₀ u b ν)
    (f : Records (reading ν (clock ν α β t) Q (σ 0)) A)
    (v : Radii (reading ν (clock ν α β t) Q (σ 0)) R)
    (r : ρ≠0) (g : ζ≠0) (i j : Label) (h : i≠j) :
    reorder σ (red ρ (|D|^3) R) i j ^ 2 *
      (LineBridge.dist ((ρ*γ)^2) ((ζ⁻¹)^2) (scaled σ D ζ ρ γ x y z A) i j)^3=1 := by
  rw [comparison g]
  exact metric_law _ (mul_ne_zero r e.positive.ne') d.d.ne'
    (hc.inverse f v e.orthogonal (σ.injective.ne h))

end LineBridge
