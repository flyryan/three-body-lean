import FastHeadFinal

/-! Taking the derivative of a linear combination and eliminating one term. -/
namespace Three.FastPivot
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}

variable {ι : Type} {A : Finset ι} {f g : ι → Code n} {a : ι → ℝ} {x : ℝ → Block n}

def combo (A : Finset ι) (f : ι → Code n) (a : ι → ℝ) :=
  ∑ i ∈ A, MvPolynomial.C (a i) * f i

theorem read (r : Block n) (A : Finset ι) (f : ι → Code n) (a : ι → ℝ) :
    value r (combo A f a) = ∑ i ∈ A, a i * value r (f i) := by
  simp only [combo,map_sum,map_mul,literal]

theorem linear (A : Finset ι) (a : ι → ℝ) (k : ∀ i, Pair m c (f i) (g i)) :
    Pair m c (combo A f a) (combo A g a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa [combo] using (Pair.num (m:=m) (c:=c) 0)
  | @insert i s p h =>
    have j := ((Pair.num (a i)).mul (k i)).add h
    simpa only [combo,Finset.sum_insert p,zero_mul,zero_add] using j

def cut (m : Data) (c : Fin n → ℝ) (F G : Code n) : Code n :=
  F * slope m c G - slope m c F * G

theorem reduce [DecidableEq ι] {i : ι} (u : i ∈ A) :
    combo (A.erase i) (fun j => cut m c (f i) (f j)) a =
    f i * combo A (fun j => slope m c (f j)) a - slope m c (f i) * combo A f a := by
  have h : combo (A.erase i) (fun j => cut m c (f i) (f j)) a =
      combo A (fun j => cut m c (f i) (f j)) a := by
    unfold combo
    rw [←Finset.sum_erase_add _ _ u]
    simp [cut,mul_comm]
  rw [h,combo,combo,combo,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold cut
  ring

end
end Three.FastPivot
