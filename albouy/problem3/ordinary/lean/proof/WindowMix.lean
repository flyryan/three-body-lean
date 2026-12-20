import WindowLeading

/-! A single recurrence holds for all constant linear combinations. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


def blend (g : ℝ →+* A) (F : ι → A) (u : ι → ℝ) := ∑ i, g (u i)*F i

lemma iter_const (d : Law D) (x : A) (a : A) (z : D a=0) (n : ℕ) :
    D^[n] (a*x)=a*D^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,prodD d,z,zero_mul,zero_add,
      Function.iterate_succ_apply']

lemma iter_blend (d : Law D) (g : ℝ →+* A) (z : ∀ t, D (g t)=0)
    (F : ι → A) (u : ι → ℝ) (n : ℕ) :
    D^[n] (blend g F u)=∑ i, g (u i)*D^[n] (F i) := by
  rw [blend,sum_iter d]
  exact Finset.sum_congr rfl (fun _ _ => iter_const d _ _ (z _) _)

lemma mix (d : Law D) (g : ℝ →+* A) (z : ∀ t, D (g t)=0)
    (a : Fin (n+1) → A) {F : ι → A} (b : ∀ i, op D a (F i)∈J) (u : ι → ℝ) :
    op D a (blend g F u)∈J := by
  have w : op D a (blend g F u)=∑ i, g (u i)*op D a (F i) := by
    simp_rw [op,iter_blend d g z,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [w]
  exact Ideal.sum_mem J fun i _ => J.mul_mem_left _ (b i)

end
end Three.Window
