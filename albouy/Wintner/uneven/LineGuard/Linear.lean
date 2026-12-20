module

public import LineGuard.Triangular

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
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

section Algebra
variable {R : Type} [CommRing R]
abbrev Vec (R : Type) := Four.Label → R
abbrev Pairs (R : Type) := Four.Label → Four.Label → R

def accel (μ : Vec R) (k : Pairs R) (X : Vec R) (i : Four.Label) :=
  ∑ j, μ j * k i j * (X j - X i)

def act (μ : Vec R) (k : Pairs R) : Vec R →ₗ[R] Vec R where
  toFun X i := accel μ k X i - accel μ k X 0
  map_add' x y := by
    have eq (i) : accel μ k (x+y) i=accel μ k x i+accel μ k y i := by
      unfold accel
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.add_apply]
      ring
    funext i
    simp only [Pi.add_apply,eq]
    ring
  map_smul' a x := by
    have eq (i) : accel μ k (a • x) i=a*accel μ k x i := by
      unfold accel
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,eq]
    ring

lemma act_entry (μ : Vec R) (k : Pairs R) (X : Vec R) (i : Label) :
    act μ k X i = accel μ k X i - accel μ k X 0 := rfl

lemma act_fix (μ : Vec R) (k : Pairs R) (X : Vec R) : act μ k X 0=0 := by
  rw [act_entry,sub_self]

lemma act_congr {μ : Vec R} {k t : Pairs R} {x : Vec R}
    (h : ∀ i j, i≠j → k i j=t i j) : act μ k x=act μ t x := by
  have w (i) : accel μ k x i=accel μ t x i := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i=j
    · simp [e]
    · rw [h i j e]
  funext i
  rw [act_entry,act_entry,w,w]

def act_op (μ : Vec R) (x : Vec R) : Pairs R →ₗ[R] Vec R where
  toFun k := act μ k x
  map_add' k t := by
    have eq (i) : accel μ (k+t) x i=accel μ k x i+accel μ t x i := by
      unfold accel
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.add_apply]
      ring
    funext i
    simp only [Pi.add_apply,act_entry,eq]
    ring
  map_smul' a k := by
    have eq (i) : accel μ (a • k) x i=a*accel μ k x i := by
      unfold accel
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,act_entry,eq]
    ring

end Algebra

def baseEdges (X : Vec ℝ) : Pairs ℝ := fun i j=>|X j-X i|⁻¹^3

def gravity (m X : Vec ℝ) := act m (baseEdges X)

lemma Balanced.grav {l : ℝ} (h : Balanced m j₂ j₃ l) :
    gravity m (sites j₂ j₃) (sites j₂ j₃) = (-l) • sites j₂ j₃ := funext h

end LineGuard
