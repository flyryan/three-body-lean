module

public import Firth.Slope

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}
open Chords

def flow (m X Y : ι→ℝ) (i : ι) (t : ℝ) :=
  ∑ j, m j * factor (X j-X i) (X j+Y j-(X i+Y i)) t

lemma flow_eq (m X Y : ι→ℝ) (i : ι) (e : t∈Ioo (0:ℝ) 1) :
    flow m X Y i t=t^2*(1-t)^2 * Beam.drive m (Beam.cast X Y t) i := by
  rw [flow,Beam.drive,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [factor_eq _ _ e, mul_left_comm,show (1-t)*(X j-X i)+t*(X j+Y j-(X i+Y i)) =
    Beam.cast X Y t j-Beam.cast X Y t i by unfold Beam.cast;ring]

lemma charge (h : 0≤r) : 0≤kick r := by
  rcases h.eq_or_lt with e|e
  · rw [←e,kick_zero]
  exact (Beam.positive e).le

lemma discharge (h : r≤0) : kick r≤0 := by
  rcases h.eq_or_lt with e|e
  · rw [e,kick_zero]
  exact (Beam.negative e).le

variable (p : Design m X Y a o c)
include p

lemma spread (i : ι) : ContinuousOn (flow m X Y i) (Icc 0 1) :=
  continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (factor_cont (nodes p j) (nodes p i))

variable (pos : ∀ i, 0<m i)
include pos

lemma origin_nonneg : 0<flow m X Y o 0 := by
  obtain ⟨_,_,xo,yo,xc,yc⟩ := p.normalized
  simp only [flow,factor_left,xo,yo,add_zero,sub_zero]
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (pos j).le
    split
    · rename_i e
      apply charge
      have h := nodes p j
      rw [e] at h ⊢
      exact h.zero.1
    exact le_rfl
  exact ⟨c,mem_univ _,by simp [xc,yc,kick,pos]⟩

lemma left_nonpos : flow m X Y c 0≤0 := by
  obtain ⟨_,_,_,_,xc,yc⟩ := p.normalized
  simp only [flow,factor_left,xc,yc,zero_add,sub_zero]
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonneg_of_nonpos (pos j).le
  split
  · rename_i e
    apply discharge
    have h := nodes p j
    rw [e] at h ⊢
    exact sub_nonpos.mpr h.zero.2
  exact le_rfl

lemma right_pos : 0<flow m X Y c 1 := by
  obtain ⟨xa,ya,_,_,xc,yc⟩ := p.normalized
  simp only [flow,factor_right,xc,yc,zero_add,sub_zero,sub_eq_zero]
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (pos j).le
    split
    · rename_i e
      apply charge
      have h := nodes p j
      rw [e] at h
      exact h.one.1
    exact le_rfl
  exact ⟨a,mem_univ _,by simp [xa,ya,kick,pos]⟩

lemma end_nonpos : flow m X Y a 1≤0 := by
  obtain ⟨xa,ya,_⟩ := p.normalized
  simp only [flow,factor_right,xa,ya,add_zero,sub_eq_zero]
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonneg_of_nonpos (pos j).le
  split
  · rename_i e
    apply discharge
    have h := nodes p j
    rw [e] at h
    exact sub_nonpos.mpr h.one.2
  exact le_rfl

end Firth
