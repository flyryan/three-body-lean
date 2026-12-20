module

public import Strait.Affine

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

/-- The ordinary Taylor homomorphism here only needs smoothness. -/
def scalar (t : ℝ) : ℕ → (ℝ→ℝ) → ℝ
  | 0,g => g t
  | n+1,g => scalar t n (deriv g) / ((n:ℝ)+1)

def jet (t : ℝ) (f : ℝ→ℝ) : ps := PowerSeries.mk fun n => scalar t n f

lemma head_jet (t : ℝ) (f : ℝ→ℝ) : atₚ 0 (jet t f)=f t := by
  rw [jet,PowerSeries.coeff_mk,scalar]

lemma jet_d (t : ℝ) (f : ℝ→ℝ) : δ (jet t f)=jet t (deriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative,jet,jet,PowerSeries.coeff_mk,PowerSeries.coeff_mk,scalar]
  exact div_mul_cancel₀ _ (by positivity)

lemma jet_eq (h : f₁=ᶠ[𝓝 t] f₂) : jet t f₁=jet t f₂ := by
  ext n
  simp only [jet,PowerSeries.coeff_mk]
  induction n generalizing f₁ f₂ with
  | zero => simp only [scalar,h.eq_of_nhds]
  | succ n ih => rw [scalar,scalar,ih h.deriv]

lemma jet_const (t r : ℝ) : jet t (fun _ => r)=pc r := by
  ext n
  rw [jet,PowerSeries.coeff_mk]
  induction n generalizing r with
  | zero => simp [scalar]
  | succ n ih =>
    rw [scalar,deriv_const',ih 0]
    simp

def Smooth (t : ℝ) (g : ℝ→ℝ) := ∀ᶠ s in 𝓝 t,ContDiffAt ℝ ∞ g s

lemma Smooth.diff (h : Smooth t f₁) : ∀ᶠ s in 𝓝 t,DifferentiableAt ℝ f₁ s :=
  h.mono fun _ w => w.differentiableAt (by simp)

lemma Smooth.more (h : Smooth t f₁) : Smooth t (deriv f₁) :=
  h.mono fun _ w => w.derivWithin (le_refl _)

lemma Smooth.add (h : Smooth t f₁) (k : Smooth t f₂) : Smooth t (fun s => f₁ s + f₂ s) :=
  (h.and k).mono fun _ w => w.1.add w.2

lemma Smooth.mul (h : Smooth t f₁) (k : Smooth t f₂) : Smooth t (fun s => f₁ s * f₂ s) :=
  (h.and k).mono fun _ w => w.1.mul w.2

lemma jet_add (h : Smooth t f₁) (k : Smooth t f₂) :
    jet t (fun s => f₁ s + f₂ s)=jet t f₁+jet t f₂ := by
  ext n
  induction n generalizing f₁ f₂ with
  | zero => rw [map_add,head_jet,head_jet,head_jet]
  | succ n ih =>
    have a := jet_eq (f₁:=deriv fun s=>f₁ s + f₂ s) ((h.diff.and k.diff).mono fun _ w => (w.1.hasDerivAt.add w.2.hasDerivAt).deriv)
    apply mul_right_cancel₀ (show (n:ℝ)+1≠0 by positivity)
    rw [← PowerSeries.coeff_derivative,← PowerSeries.coeff_derivative,jet_d,a,ih h.more k.more,
      map_add (δ),jet_d,jet_d]

end Strait
