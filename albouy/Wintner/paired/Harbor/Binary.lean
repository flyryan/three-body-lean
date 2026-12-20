module

public import Harbor.Traverse

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

structure Pair (u : Row ι ℝ) (i j : ι) : Prop where
  apart : i≠j
  same : u j=u i
  alone : ∀ k, u k=u i → k=i ∨ k=j

lemma Pair.two (a : Pair u i j) : cluster u i = {i,j} := by
  ext k
  rw [inside,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨a.alone k,fun e=>by rcases e with rfl | rfl; exact rfl; exact a.same⟩

def beyond (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (D : Row ι ℝ × V ℝ) :=
  ∑ k∈(cluster u i)ᶜ,(m k * (len (D.1 k-D.2))⁻¹ ^ 3) • (D.1 k-D.2)

lemma beyond_smooth (m : ι→ℝ) (u : Row ι ℝ) (i : ι) :
    ContDiffAt ℝ 1 (beyond m u i) (u,u i) := by
  apply ContDiffAt.sum
  intro j s
  have p : u j - u i ≠ 0 :=
    sub_ne_zero.mpr fun eq=> Finset.mem_compl.mp s (inside.mpr eq)
  have d : ContDiffAt ℝ 1 (fun D:Row ι ℝ × V ℝ=>len (D.1 j-D.2)) (u,u i) :=
    (cont_len p).comp (f:=fun D:Row ι ℝ × V ℝ=>D.1 j-D.2) (u,u i) (by fun_prop)
  exact (contDiffAt_const.mul ((d.inv (len_pos p).ne').pow 3)).smul (by fun_prop)

def residual (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) (Q : Row ι ℝ) :=
  remote m u i Q j - remote m u i Q i

lemma Pair.central (a : Pair u i j) (m : ι→ℝ) (Q : Row ι ℝ) :
    force m Q j-force m Q i =
      (-(m i + m j) / len (Q j-Q i)^3) • (Q j-Q i)+residual m u i j Q := by
  have p (k : ι) : force m Q k = (∑ l∈cluster u i,toward m Q k l)+remote m u i Q k :=
    (Finset.sum_add_sum_compl (cluster u i) (toward m Q k)).symm
  simp only [p,residual,a.two,Finset.sum_pair a.apart,toward,sub_self,smul_zero,zero_add,add_zero]
  rw [len_sub,←neg_sub (Q j) (Q i),smul_neg]
  ext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Harbor
