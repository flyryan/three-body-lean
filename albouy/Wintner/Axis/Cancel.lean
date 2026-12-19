module

public import Axis.Bundle

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}

namespace Bundle
variable (u : Bundle D S x d w)
include u

theorem coefficient (p : i∈S) (z : D (x i)≠0) : collected S x w i=0 := by
  by_contra bad
  obtain ⟨T,sub,n,j,e⟩ := transversal (fun k => x k^2) S p
  let W := collected S x w
  let A := T.filter fun k => W k≠0
  have b : A⊆T := filter_subset _ _
  have s := Subset.trans b sub
  have h : Sheet D A x d W := by
    refine ⟨(fun k _ => u.const k),(fun _ h => (mem_filter.mp h).2),
      (fun k h => u.roots k (s h)),(fun k h => (u.positive k (s h)).ne'),
      (fun _ h _ t f => j (b h) (b t) f),(card_le_card s).trans u.size,
      u.few.mono s,u.rank.mono s,?_,?_⟩
    · exact (u.drop_zero sub j e (f:=x) (fun _ _ h => h) (fun _ _ h => h)).trans u.f
    exact (u.drop_zero sub j e (f:=fun k => D (x k)) (fun _ _ h => congrArg D h)
      (fun _ _ h => by rw [h,map_neg])).trans u.g
  exact z (h.exclude (mem_filter.mpr ⟨n,bad⟩))

theorem opposite (p : i∈S) (z : D (x i)≠0) :
    ∃ j∈S, j≠i ∧ x j= -x i ∧ w i=w j := by
  classical
  have e := u.coefficient p z
  unfold collected at e
  let T := S.filter (fun k => x k^2=x i^2)
  have b : i∈T := mem_filter.mpr ⟨p,rfl⟩
  rw [←add_sum_erase _ _ b,ite_eq_left rfl] at e
  have g (j : ι) (m : j∈T.erase i) : j≠i ∧ j∈S ∧ x j= -x i := by
    obtain ⟨n,h⟩ := mem_erase.mp m
    obtain ⟨a,t⟩ := mem_filter.mp h
    exact ⟨n,a,(sq_eq_sq_iff_eq_or_eq_neg.mp t).resolve_left (fun l => n (u.unique a p l))⟩
  have c : (T.erase i).Nonempty := by
    by_contra bad
    have s := not_nonempty_iff_eq_empty.mp bad
    change w i + (∑ j∈T.erase i, if x j=x i then w j else -w j) = 0 at e
    rw [s,sum_empty,add_zero] at e
    exact u.nz _ p e
  obtain ⟨j,h⟩ := c
  obtain ⟨m,n,r⟩ := g j h
  refine ⟨j,n,m,r,?_⟩
  rw [sum_eq_single_of_mem _ h,ite_eq_right (fun f => m (u.unique n p f)),←sub_eq_add_neg] at e
  · exact sub_eq_zero.mp e
  intro k t a
  have l := g k t
  exact (a (u.unique l.2.1 n (l.2.2.trans r.symm))).elim
end Bundle
end Axis
