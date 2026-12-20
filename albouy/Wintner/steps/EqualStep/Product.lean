module

public import EqualStep.Atoms

@[expose] public section
namespace EqualStep.Pack
open Finset

variable {s : Site} {X : List ℝ} {x y : Wire} {r t : ℝ}

lemma Sound.raw (p : Sound s X x r) (q : Sound s X y t) :
    Sound s X (rawProduct s x y) (r*t) := by
  intro h
  simp only [rawProduct,Bool.and_eq_true] at h
  obtain ⟨d,ι,i,j,a,k,f,l,g,e⟩:=p h.1.1
  obtain ⟨d',κ,i',j',b,m,f',l',g',e'⟩:=q h.1.2
  refine ⟨mul_ne_zero d d',ι × κ,inferInstance,inferInstance,
    fun ij => a ij.1*b ij.2, fun ij => k ij.1+m ij.2,
    fun ij => (address (X:=X) (f ij.1) (f' ij.2) h.2).1,?_,?_,?_⟩
  · have p : 0 ≤ ∑ i, |a i| := sum_nonneg fun _ _ => abs_nonneg _
    have q : 0 ≤ ∑ i, |b i| := sum_nonneg fun _ _ => abs_nonneg _
    simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul,rawProduct]
    exact mul_le_mul l l' q (p.trans l)
  · simp only [Fintype.sum_prod_type,rawProduct]
    rw [←g,←g',sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [pow_add]
    ring
  · simp only [Fintype.sum_prod_type,rawProduct,Nat.cast_mul]
    rw [mul_mul_mul_comm,←e,←e',sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [(address (X:=X) (f u) (f' v) h.2).2,Int.cast_mul]
    ring

lemma Sound.multiply (p : Sound s X x r) (q : Sound s X y t) :
    Sound s X (times s x y) (r*t) := by
  unfold times
  split
  next h => rw [p.test h,zero_mul]; simpa using const s X 0
  split
  next h => rw [q.test h,mul_zero]; simpa using const s X 0
  exact p.raw q

end EqualStep.Pack
