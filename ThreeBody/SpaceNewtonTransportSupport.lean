module

public import ThreeBody.SpaceNewtonTightPhysical

/-! # Deterministic bounds on all linear functionals of a correlated error vector. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

abbrev Grid (ι : Type) := ι → ι → ℤ

noncomputable def observe (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

noncomputable def form (G : Grid ι) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (G i j:ℝ) * w i * w j

/-- Controls the error in every linear functional simultaneously. K is
the initial weight. m counts successive deterministic error injections.
This condition does not use a probability distribution. -/
def Supported (K S m : ℕ) (G : Grid ι) (x : ι → ℝ) : Prop :=
  ∀ w, ((S:ℝ)*observe w x)^2 ≤ (((K:ℝ)+m)/K) * form G w

def diag [DecidableEq ι] (q : ι → ℤ) : Grid ι := fun i j => if i = j then q i else 0

def allowance (S k : ℕ) (r : ι → ℚ) (i : ι) : ℤ :=
  ⌈(Fintype.card ι:ℚ)*k*(S*r i)^2⌉

lemma form_sum (G H : Grid ι) (w : ι → ℝ) :
    form (fun i j => G i j + H i j) w = form G w + form H w := by
  simp only [form,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma form_diag [DecidableEq ι] (q : ι → ℤ) (w : ι → ℝ) :
    form (diag q) w = ∑ i, (q i:ℝ)*w i^2 := by
  simp [form,diag,sq,mul_assoc,ite_mul]

lemma sqsum (u : ι → ℝ) :
    (∑ i, u i)^2 ≤ (Fintype.card ι:ℝ) * ∑ i, u i^2 := by
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) u

lemma box_form [DecidableEq ι] (S k : ℕ) {x : ι → ℝ} {r : ι → ℚ}
    (h : ∀ i, |x i| ≤ (r i:ℝ)) (w : ι → ℝ) :
    (k:ℝ) * ((S:ℝ)*observe w x)^2 ≤ form (diag (allowance S k r)) w := by
  rw [form_diag,observe,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sqsum _) (Nat.cast_nonneg k)).trans ?_
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ha := (Rat.cast_le (K := ℝ)).mpr (Int.le_ceil ((Fintype.card ι:ℚ)*k*(S*r i)^2))
  push_cast at ha
  have hu := (sq_le_sq.mpr ((h i).trans (le_abs_self _)) : (x i)^2 ≤ (r i:ℝ)^2)
  unfold allowance
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  rw [show (k:ℝ)*Fintype.card ι*((S:ℝ)*(w i*x i))^2 =
    ((Fintype.card ι:ℝ)*k*S^2*w i^2)*x i^2 by ring]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

theorem at_start [DecidableEq ι] (hk : 0 < K) (S : ℕ) {x : ι → ℝ} {r : ι → ℚ}
    (h : ∀ i, |x i| ≤ (r i:ℝ)) : Supported K S 0 (diag (allowance S 1 r)) x := by
  intro w
  have hp : (K:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa only [Nat.cast_zero,add_zero,div_self hp,Nat.cast_one,one_mul] using
    box_form S 1 h w

end Transport

end Newton

end ThreeBody.Space
