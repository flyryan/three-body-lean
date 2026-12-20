module

public import LinePack.Cell

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

variable {s : Site} {X : List K} {x y : Cell s} {r t : K}

lemma Sound.congr (p : Sound X x r) (h : r=t) : Sound X x t := h ▸ p

lemma Sound.minus (a : Sound X x r) : Sound X (-x) (-r) := by
  intro h
  obtain ⟨ι,i,j,w,k,f,l,g,e⟩:=a h
  refine ⟨ι,i,j,fun t => -w t,k,f,?_,?_,?_⟩
  · simp only [abs_neg];exact l
  · simp only [neg_mul,sum_neg_distrib,g];rfl
  · simp only [Int.cast_neg,neg_mul,sum_neg_distrib,e]

lemma Sound.add (p : Sound X x r) (q : Sound X y t) : Sound X (x+y) (r+t) := by
  intro h
  change (x.ok && y.ok)=true at h
  obtain ⟨a₀,b₀⟩:=Bool.and_eq_true _ _ |>.mp h
  obtain ⟨ι,i,j,a,k,f,l,g,e⟩:=p a₀
  obtain ⟨κ,i',j',b,m,f',l',g',e'⟩:=q b₀
  refine ⟨ι ⊕ κ,inferInstance,inferInstance,Sum.elim a b,Sum.elim k m,?_,?_,?_,?_⟩
  · intro j
    cases j with
    | inl n => exact (promote (f n) (f' (Classical.choice i'))).1
    | inr n => exact (promote (f (Classical.choice i)) (f' n)).2
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact add_le_add l l'
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,g,g']
    rfl
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,e,e']

lemma Sound.sub (p : Sound X x r) (q : Sound X y t) : Sound X (x-y) (r-t) := by
  rw [sub_eq_add_neg r]
  exact p.add q.minus

lemma Sound.joint_product (p : Sound X x r) (q : Sound X y t) :
    Sound X (raw x y) (r*t) := by
  intro h
  simp only [raw,Bool.and_eq_true] at h
  obtain ⟨ι,i,j,a,k,f,l,g,e⟩:=p h.1.1
  obtain ⟨κ,i',j',b,m,f',l',g',e'⟩:=q h.1.2
  refine ⟨ι × κ,inferInstance,inferInstance,
    fun ij => a ij.1*b ij.2, fun ij => k ij.1+m ij.2,
    fun ij => (address (X:=X) (f ij.1) (f' ij.2) h.2).1,?_,?_,?_⟩
  · have p : 0 ≤ ∑ i, |a i| := sum_nonneg fun _ _ => abs_nonneg _
    have q : 0 ≤ ∑ i, |b i| := sum_nonneg fun _ _ => abs_nonneg _
    simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul,raw]
    exact mul_le_mul l l' q (p.trans l)
  · simp only [Fintype.sum_prod_type,raw]
    rw [←g,←g',sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [pow_add]
    ring
  · simp only [Fintype.sum_prod_type]
    rw [←e,←e',sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [(address (X:=X) (f u) (f' v) h.2).2,Int.cast_mul]
    ring


lemma Sound.mul (p : Sound X x r) (q : Sound X y t) : Sound X (x*y) (r*t) := by
  change Sound X (product x y) _
  unfold product
  split
  next h => rw [p.empty h,zero_mul];exact zero s X
  split
  next h => rw [q.empty h,mul_zero];exact zero s X
  exact p.joint_product q

def link (s : Site) (X : List K) : Link (Cell s) K :=
  ⟨Sound X,zero s X,Sound.add,Sound.sub,Sound.mul⟩

lemma Sound.same [CharP K 67] {n : ℕ} (p : Sound X x r) (q : Sound X y t)
    (w : verify n (x-y)=true) : r=t := sub_eq_zero.mp ((p.sub q).test w)

end LinePack
