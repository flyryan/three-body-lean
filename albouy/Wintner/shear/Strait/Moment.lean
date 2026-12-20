module

public import Strait.Gauge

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

def pull (m X : ι→ℝ) (i j : ι) := m j*(|X j-X i|⁻¹)^3*(X j-X i)

def mean (m X : ι→ℝ) (F : ι→ι→ℝ) := fun i => ∑ j,pull m X i j*F i j

def moment (m X Y : ι→ℝ) (n : ℕ) :=
  mean m X (fun i j => (rel X Y i j)^n)

def Lower (m X Y : ι→ℝ) (L : Grid ι) (k : ℕ) :=
  ∀ n<k,L.Holds (moment m X Y n)

lemma decompose (p : Polynomial ℝ) (d : p.natDegree≤k) (m X Y : ι→ℝ) :
    mean m X (fun i j=>p.eval (rel X Y i j)) =
      fun i=>∑ n∈range (k+1), moment m X Y n i*p.coeff n := by
  funext i
  simp only [mean,moment,Finset.sum_mul]
  rw [Finset.sum_comm (s:=range (k+1))]
  apply sum_congr rfl
  intro j _
  conv_lhs =>
    rhs
    rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree<k+1 from Nat.lt_succ_of_le d)]
  rw [eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  ring

lemma decompose_edge (p : Polynomial ℝ) (m X Y : ι→ℝ)
    (e : ∀ i j,i ≠ j → F i j = p.eval (rel X Y i j)) :
    mean m X F = mean m X (fun i j=>p.eval (rel X Y i j)) := by
  funext i
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h,pull]
  rw [e i j h]

lemma Tag.response (d : Tag X Y F k r) (e : Lower m X Y L k) (i : ι) :
    L.err (mean m X F) i = r*L.err (moment m X Y k) i := by
  obtain ⟨p,a,c,f⟩ := d
  have v : L.Holds (fun i=>∑ n∈range k,moment m X Y n i*p.coeff n) :=
    Grid.collection (fun n h => e n (mem_range.mp h)) p.coeff
  have g := v i
  rw [decompose_edge p m X Y f,decompose p a]
  simp only [Grid.err,sum_range_succ,c] at g ⊢
  linear_combination g

lemma all_lower (f : Lower m X Y L (k+1)) (p : Polynomial ℝ) (d : p.natDegree≤k) :
    L.Holds (mean m X (fun i j=>p.eval (rel X Y i j))) := by
  rw [decompose p d]
  exact Grid.collection (fun n h => f n (mem_range.mp h)) p.coeff

end Strait
