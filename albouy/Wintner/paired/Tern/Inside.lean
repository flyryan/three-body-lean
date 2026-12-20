module

public import Tern.Outside

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

/-- Signed coefficient of the only slowly decaying term. -/
def portion (m:ι→ℝ) (o i l:ι):ℝ:=if l=o then m i else if l=i then -m o else 0

lemma portion_bound (p:∀l,0<m l) (o i l r:ι) :
    |portion m o i r-portion m o i l|≤m o+m i:=by
  have a (j:ι): -m o≤portion m o i j ∧ portion m o i j≤m i:=by
    have := p o
    have := p i
    unfold portion
    split_ifs <;> constructor <;> linarith
  exact abs_le.mpr ⟨by linarith [a l,a r],by linarith [a l,a r]⟩

variable [Fintype ι]

lemma decompose (d:Quad u o i j k) (m:ι→ℝ) (Q:Row ι ℝ) (l:ι):
    Four.force m Q l=(portion m o i l*(len (Q i-Q o))⁻¹^3) • (Q i-Q o)+remote m u l Q l:=by
  have e:cluster u i=cluster u o:=by ext j;rw [inside,inside,d.same]
  have h:Four.force m Q l=(∑ r∈cluster u l,toward m Q l r)+remote m u l Q l:=
    (Finset.sum_add_sum_compl (cluster u l) (toward m Q l)).symm
  rw [h]
  congr 1
  rcases d.all l with t|t|t|t
  · rw [t,d.pair.two,Finset.sum_pair d.apart]
    simp only [toward,sub_self,smul_zero,zero_add,portion,ite_true]
  · rw [t,e,d.pair.two,Finset.sum_pair d.apart]
    simp only [toward,sub_self,smul_zero,add_zero,portion,ite_eq_right d.apart.symm,ite_true]
    rw [len_sub,←neg_sub (Q i) (Q o),smul_neg,neg_mul,neg_smul]
  · rw [t,d.unique_j,Finset.sum_singleton]
    simp only [toward,sub_self,smul_zero,portion,ite_eq_right d.oj.symm,ite_eq_right d.ij.symm,zero_mul,zero_smul]
  rw [t,d.swap.unique_j,Finset.sum_singleton]
  simp only [toward,sub_self,smul_zero,portion,ite_eq_right d.swap.oj.symm,
    ite_eq_right d.swap.ij.symm,zero_mul,zero_smul]

def outside (m:ι→ℝ) (u:Row ι ℝ) (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool)
    (o:ι) (Q:Row ι ℝ) (l:ι) := remote m u l Q l-remote m u l (partner π Z b o Q) l

lemma Twins.delta (d:Twins m u o i j k π b) (Z:V ℝ) (Q:Row ι ℝ) (l:ι):
    Four.force m Q l-move Z b (Four.force m Q (π l)) =
     (portion m o i l*(len (Q i-Q o))⁻¹^3) • defect π Z b Q o i+outside m u π Z b o Q l:=by
  have y:Four.force m (partner π Z b o Q) l=move Z b (Four.force m Q (π l)):=
    image_force d.weights Z _ b _ _
  rw [←y,decompose d.toQuad,decompose d.toQuad,partner_gap,d.length]
  unfold defect outside
  simp only [smul_sub]
  abel

lemma Twins.defect_acc (d:Twins m u o i j k π b) (Z:V ℝ) (Q:Row ι ℝ) (l r:ι):
    defect π Z b (Four.force m Q) l r=
      ((portion m o i r-portion m o i l)*(len (Q i-Q o))⁻¹^3) • defect π Z b Q o i+
      (outside m u π Z b o Q r-outside m u π Z b o Q l):=by
  rw [sub_mul,sub_smul]
  have a:=congrArg₂ (·-·) (d.delta Z Q r) (d.delta Z Q l)
  rw [defect,move_sub]
  linear_combination (norm:=abel) a

end Tern
