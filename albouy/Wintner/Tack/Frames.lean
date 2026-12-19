module

public import Tack.Model

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma turn (D : Diagram m X Y) (l : All a b c d) (e : m a=m b)
    (o : Y a≠0) (r : Y a= -Y b) (u : Y c=0) (v : Y d=0) : Frame m Y := by
  refine ⟨_,false,⟨a,b,c,d,l,Or.inl ⟨rfl,rfl⟩⟩,swap_same e,?_,?_⟩
  · simpa only [polarity, Bool.false_eq_true, ite_false, neg_mul,one_mul] using swap_neg l r u v
  intro Z _ h i
  rw [l.sum,u,v,← e,← neg_eq_iff_eq_neg.mpr r] at h
  have s : Z a=Z b := sub_eq_zero.mp ((mul_eq_zero.mp
    (show m a*Y a*(Z a-Z b)=0 by linear_combination h)).resolve_left
      (mul_ne_zero (D.mass a).ne' o))
  simpa [polarity] using swap_same s i

lemma reflect (D : Diagram m X Y) (l : All a b c d)
    (e : m a=m b) (u : m c=m d)
    (p : Y a=Y b) (f : Y c=Y d) (v : Y a≠Y c) : Frame m Y := by
  refine ⟨_,true,⟨a,b,c,d,l,Or.inr ⟨rfl,rfl⟩⟩,l.mid.masses e u,?_,?_⟩
  · simpa only [polarity, ite_true, neg_neg,one_mul] using l.mid.masses p f
  intro Z h j i
  rw [l.sum,e,u] at h
  rw [l.sum,e,u,p,f] at j
  have r : Z a+Z b=0 := by
    apply (mul_eq_zero.mp (show (Y b-Y d)*m b*(Z a+Z b)=0 by
      linear_combination j-Y d*h)).resolve_left
    rw [p,f] at v
    exact mul_ne_zero (sub_ne_zero.mpr v) (D.mass _).ne'
  have t : Z c+Z d=0 := by
    apply (mul_eq_zero.mp (show m d*(Z c+Z d)=0 by linear_combination h-m b*r)).resolve_left
    exact (D.mass _).ne'
  simpa only [polarity, ite_true, neg_mul, one_mul] using
    four_neg l (eq_neg_of_add_eq_zero_left r) (eq_neg_of_add_eq_zero_left t) i

end Tack
