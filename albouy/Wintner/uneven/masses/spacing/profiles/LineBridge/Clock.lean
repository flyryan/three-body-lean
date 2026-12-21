module

public import LineBridge.Origin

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

def clock (ν α β t : ℝ) := -(2*ν+α+β*t)
def direction (x y z : Tilt.V ℝ) : Slot→Tilt.V ℝ := triple x y z
def unit (D ζ ρ γ : ℝ) : Slot→ℝ := triple D⁻¹ (D⁻¹*ζ) (D⁻¹/(ρ*γ))

variable (e : Alignment u b o x y z α β γ)
  (d : Units (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V D t ν η δ)

include d e

lemma units_start (r : Slot) (i : Label) :
    unit D ζ ρ γ r*axis u (σ 0) (direction x y z r) (σ i)=initial U V r i := by
  have hd:=d.d.ne'
  cases r
  · rw [unit,direction,triple,triple,origin_x d,inv_mul_cancel_left₀ hd,initial]
  · rw [direction,triple,(origin_y e i).1,mul_zero]
    rfl
  rw [direction,triple,(origin_y e i).2,mul_zero]
  rfl

lemma units_speed (h : ρ*ζ*δ=1) (r : Slot) (i : Label) :
    unit D ζ ρ γ r * (ρ * shiftTerm ν (clock ν α β t) u b (σ 0) (direction x y z r) (σ i))=
      speed U V (β/ζ) (t/δ) r i := by
  have hd:=d.d.ne'
  have hb:=d.bend
  have hr : ρ≠0:=fun t=>by rw [t,zero_mul,zero_mul] at h; exact zero_ne_one h
  have hz : ζ≠0:=fun t=>by rw [t,mul_zero,zero_mul] at h; exact zero_ne_one h
  cases r
  · simp only [unit,direction,triple,speed,Pi.smul_apply,smul_eq_mul,shiftTerm,clock,
      origin_bx e d,origin_x d]
    rw [div_mul_eq_mul_div,eq_div_iff hz]
    field_simp
    linear_combination β*T U V i*h
  · simp only [unit,direction,triple,speed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,shiftTerm,
      (origin_y e i).1,origin_by d,mul_zero,add_zero]
    field_simp
    linear_combination (t*X U V i+δ*T U V i)*h
  simp only [unit,direction,triple,speed,shiftTerm,(origin_y e i).2,origin_bz e d,mul_zero,add_zero]
  field_simp [e.positive.ne']

omit e in
lemma clock_choice (h : β=0 ∨ 4*β^2=1 ∨ 4*β^2=3) :
    ∃ ρ ζ : ℝ,ρ*ζ*δ=1 ∧ ζ≠0 ∧ ρ≠0 ∧ exceptional (β/ζ) ((ζ⁻¹)^2) := by
  have f (z : ℝ) (hz : z≠0) (he : exceptional (β/z) ((z⁻¹)^2)) :
      ∃ ρ ζ : ℝ,ρ*ζ*δ=1 ∧ ζ≠0 ∧ ρ≠0 ∧ exceptional (β/ζ) ((ζ⁻¹)^2) :=
    ⟨(z*δ)⁻¹,z,by rw [mul_assoc,inv_mul_cancel₀ (mul_ne_zero hz d.bend)],
      hz,inv_ne_zero (mul_ne_zero hz d.bend),he⟩
  by_cases b : β=0
  · exact f 1 one_ne_zero (.inl ⟨by rw [b,zero_div],by norm_num⟩)
  apply f β b
  rw [div_self b,inv_pow]
  rcases h with j|j|j
  · exact False.elim (b j)
  · exact .inr (.inl ⟨rfl,by rw [inv_eq_iff_eq_inv];linarith⟩)
  exact .inr (.inr ⟨rfl,by rw [inv_eq_iff_eq_inv];norm_num;linarith⟩)

end LineBridge
