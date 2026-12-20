module

public import LineGuard.Labels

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
def Balanced (m : Label→ℝ) (j₂ j₃ l : ℝ) : Prop :=
  ∀ i, pull j₂ j₃ m i-pull j₂ j₃ m 0 = -l*sites j₂ j₃ i

variable {l : ℝ}

private theorem to_right (w d : ℝ) (h : 0 < d) :
    w * |d|⁻¹^3 * d=w/d^2 := by
  rw [abs_of_pos h]
  field_simp

private theorem to_left (w a b : ℝ) (h : b<a) :
    w * |b-a|⁻¹^3 * (b-a)= -w/(a-b)^2 := by
  rw [←neg_sub a b, abs_neg,mul_neg,to_right _ _ (sub_pos.mpr h)]
  ring

lemma pull_rows (m : Label→ℝ) (h : 2<j₂) (k : j₂<j₃) :
    pull j₂ j₃ m 0 = m 1/4 + m 2/j₂^2 + m 3/j₃^2 ∧
    pull j₂ j₃ m 1 = -m 0/4 + m 2/(j₂-2)^2 + m 3/(j₃-2)^2 ∧
    pull j₂ j₃ m 2 = -m 0/j₂^2 - m 1/(j₂-2)^2 + m 3/(j₃-j₂)^2 ∧
    pull j₂ j₃ m 3 = -m 0/j₃^2 - m 1/(j₃-2)^2 - m 2/(j₃-j₂)^2 := by
  have ht : 2<j₃:=lt_trans h k
  have hu : 0<j₂:=by linarith
  have hv : 0<j₃:=by linarith
  simp only [pull,Four.Label,Fin.sum_univ_four,
    show sites j₂ j₃ 0=0 from rfl,show sites j₂ j₃ 1=2 from rfl,
    show sites j₂ j₃ 2=j₂ from rfl,show sites j₂ j₃ 3=j₃ from rfl]
  simp only [to_left _ _ _ h,to_left _ _ _ k,to_left _ _ _ ht, to_left _ _ _ hu,
    to_left _ _ _ hv,to_right _ _ (sub_pos.mpr h),to_right _ _ (sub_pos.mpr k),
    to_right _ _ (sub_pos.mpr ht),sub_self,sub_zero,to_right _ _ hu,to_right _ _ hv]
  norm_num
  (repeat' apply And.intro) <;> ring

lemma Balanced.centrality (q : Balanced m j₂ j₃ l) (h : 2<j₂) (k : j₂<j₃) :
    Centrality j₂ j₃ l (m 0) (m 1) (m 2) (m 3) := by
  obtain ⟨a,b,c,d⟩:= pull_rows m h k
  have e:=q 1
  have f:=q 2
  have g:=q 3
  rw [a,b] at e
  rw [a,c] at f
  rw [a,d] at g
  norm_num [sites] at e f g
  exact ⟨h,k,by linarith,by linarith,by linarith⟩

end LineGuard
