module

public import Strait.Jet

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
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

lemma jet_mul (h : Smooth t f₁) (k : Smooth t f₂) :
    jet t (fun s => f₁ s * f₂ s)=jet t f₁*jet t f₂ := by
  ext n
  induction n generalizing f₁ f₂ with
  | zero =>
    rw [head_jet,PowerSeries.coeff_zero_eq_constantCoeff,map_mul]
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,head_jet,head_jet]
  | succ n ih =>
    have a := jet_eq (f₁:=deriv fun s=>f₁ s * f₂ s)
      (f₂:=fun s=>deriv f₁ s*f₂ s + f₁ s*deriv f₂ s)
      ((h.diff.and k.diff).mono fun _ w => (w.1.hasDerivAt.mul w.2.hasDerivAt).deriv)
    apply mul_right_cancel₀ (show (n:ℝ)+1≠0 by positivity)
    rw [← PowerSeries.coeff_derivative,← PowerSeries.coeff_derivative,jet_d,a,
      jet_add (h.more.mul k) (h.mul k.more),map_add,ih h.more k,ih h k.more,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,jet_d,jet_d,map_add,mul_comm (jet t f₂),add_comm]

structure Reads (t : ℝ) (f : ℝ→ℝ) (r : ps) : Prop where
  regular : Smooth t f
  series : jet t f=r

lemma read_const (t r : ℝ) : Reads t (fun _ => r) (pc r) :=
  ⟨Eventually.of_forall fun _ => contDiffAt_const,jet_const t r⟩

lemma Reads.add (h : Reads t f₁ f) (e : Reads t f₂ g) :
    Reads t (fun s => f₁ s+f₂ s) (f+g) :=
  ⟨h.regular.add e.regular,by rw [jet_add h.regular e.regular,h.series,e.series]⟩

lemma Reads.mul (h : Reads t f₁ f) (e : Reads t f₂ g) :
    Reads t (fun s => f₁ s*f₂ s) (f*g) :=
  ⟨h.regular.mul e.regular,by rw [jet_mul h.regular e.regular,h.series,e.series]⟩

lemma Reads.sub (h : Reads t f₁ f) (e : Reads t f₂ g) :
    Reads t (fun s => f₁ s-f₂ s) (f-g) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    h.add ((read_const t (-1)).mul e)

lemma Reads.pow (h : Reads t f₁ f) (n : ℕ) :
    Reads t (fun s => f₁ s^n) (f^n) := by
  induction n with
  | zero => simpa using read_const t 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma Reads.zero (h : Reads t f₁ f) (e : ∀ᶠ s in 𝓝 t,f₁ s=0) : f=0 := by
  rw [← h.series,jet_eq (f₂:=fun _=>0) e,jet_const,map_zero]

lemma Reads.same (h : Reads t f₁ f) (j : Reads t f₂ g) (e : f₁=ᶠ[𝓝 t] f₂) :
    f=g := by rw [←h.series,←j.series,jet_eq e]

lemma Reads.head (h : Reads t f₁ f) : atₚ 0 f = f₁ t := by rw [←h.series,head_jet]

lemma Reads.rate (h : Reads t f₁ f) (e : ∀ᶠ s in 𝓝 t, HasDerivAt f₁ (f₂ s) s) :
    jet t f₂=δ f := by
  rw [←h.series,jet_d]
  exact jet_eq (e.mono fun _ w => w.deriv.symm)

end Strait
