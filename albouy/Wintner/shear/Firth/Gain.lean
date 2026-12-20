module

public import Firth.First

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
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}

lemma Gain.congr (h : Gain n f₁ r) (k : f₁ =ᶠ[atTop] f₂) : Gain n f₂ r :=
  Filter.Tendsto.congr' ((EventuallyEq.refl _ _).mul k) h

lemma Gain.shift (h : Gain n f₁ r) : Gain (n+1) (fun t => f₁ t/t) r := by
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [pow_succ];field_simp

lemma Gain.integrate (h : Gain (n+1) f₂ r) (e : 0<n)
    (d : ∀ᶠ t in atTop, HasDerivAt f₁ (f₂ t) t) (l : Tendsto f₁ atTop (𝓝 0)) :
    Gain n f₁ (-r/n) := by
  have w : Fits (fun t => t^(n+1)*f₂ t) (fun _ => C r) 0 := by
    refine ⟨fun _ _ => by simp,?_⟩
    have z := (show Tendsto _ _ _ from h).sub_const r
    rw [sub_self] at z
    simpa [Tiny,Horizon.cut] using z
  have f := w.raise e (g:=f₁) (by
    filter_upwards [eventually_gt_atTop (0:ℝ),d] with t ht hd
    rw [show t^(n+1)*f₂ t/t^n/t=f₂ t by rw [pow_succ];field_simp]
    exact hd) l
  have v : (primitive n (C r)).natDegree≤0 :=
    (primitive_degree _ _).trans (by simp)
  let k := (primitive n (C r)).coeff 0
  have q : -(n:ℝ)*k=r := by
    have a := primitive_eq n e (C r)
    rw [eq_C_of_natDegree_le_zero v,derivative_C] at a
    apply Polynomial.C_injective (R:=ℝ)
    simpa only [map_mul,map_neg,neg_mul,zero_sub] using a
  have y : k = -r/n := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [←y]
  simpa only [Gain,sub_zero,liftOp,zero_add] using f.value

lemma Gain.twice (h : Gain (n+2) f₃ r) (e : 0<n)
    (d : ∀ᶠ t in atTop, HasDerivAt f₁ (f₂ t) t)
    (d' : ∀ᶠ t in atTop, HasDerivAt f₂ (f₃ t) t)
    (l : Tendsto f₁ atTop (𝓝 0)) (l' : Tendsto f₂ atTop (𝓝 0)) :
    Gain n f₁ (r/(((n:ℝ)+1)*n)) := by
  have a := (h.integrate (by omega) d' l').integrate e d l
  convert a using 1
  push_cast; rw [div_eq_mul_inv r,mul_inv_rev]; ring

end Firth
