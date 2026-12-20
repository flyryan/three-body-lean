module

public import Harbor.Group
public import Horizon.Forces
public import Horizon.Trend

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

def toward (m : ι→ℝ) (Q : Row ι ℝ) (i j : ι) : V ℝ :=
  (m j * (len (Q j-Q i))⁻¹ ^ 3) • (Q j - Q i)

def remote (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Q : Row ι ℝ) (j : ι) :=
  ∑ k∈(cluster u i)ᶜ,toward m Q j k

omit [Fintype ι] in
lemma balance (m : ι→ℝ) (s : Finset ι) (Q : Row ι ℝ) :
    ∑ i∈s,m i • ∑ j∈s,toward m Q i j=0 := by
  have k (i j : ι) : m i • toward m Q i j= -(m j • toward m Q j i) := by
    rw [toward,toward,smul_smul,smul_smul,len_sub,←smul_neg,neg_sub,←mul_assoc,←mul_assoc,
      mul_comm (m i) (m j)]
  simp only [Finset.smul_sum]
  have h : ∑ i∈s,∑ j∈s,m i • toward m Q i j= -(∑ i∈s,∑ j∈s,m i • toward m Q i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>k i j
  ext k
  exact eq_zero_of_neg_eq (congrFun h.symm k)

lemma external (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Q : Row ι ℝ) :
    mean m u i (force m Q) = mean m u i (remote m u i Q) := by
  have k (j : ι) : force m Q j = (∑ k∈cluster u i,toward m Q j k)+remote m u i Q j :=
    (Finset.sum_add_sum_compl (cluster u i) (toward m Q j)).symm
  simp only [mean,k,smul_add,Finset.sum_add_distrib,balance,zero_add]

omit [Fintype ι] in
lemma spread_force {Q : Row ι ℝ} {i j : ι} (m : ι→ℝ) (p : Q j≠Q i) :
    ContinuousAt (fun s=>toward m s i j) Q := by
  have v : ContinuousAt (fun s:Row ι ℝ=>s j-s i) Q := by fun_prop
  have e : ContinuousAt (fun s:Row ι ℝ=>len (s j-s i)) Q :=
    (cont_len (n:=1) (sub_ne_zero.mpr p)).continuousAt.comp (f:=fun s:Row ι ℝ=>s j-s i) v
  exact (continuousAt_const.mul ((e.inv₀ (len_pos (sub_ne_zero.mpr p)).ne').pow 3)).smul v

end Harbor
