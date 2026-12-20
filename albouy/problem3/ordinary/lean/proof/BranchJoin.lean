import LocusFinal

/-! Adjoin a finite set of roots in any order. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


def join (S : Subring E) (r : J → E) (I : Finset J) : Subring E where
  carrier := {x | ∀ T : Subring E, S≤T → (∀ j∈I, r j∈T) → x∈T}
  zero_mem' := fun _ _ _ => Subring.zero_mem _
  one_mem' := fun _ _ _ => Subring.one_mem _
  add_mem' a b t z h := t.add_mem (a t z h) (b t z h)
  mul_mem' a b t z h := t.mul_mem (a t z h) (b t z h)
  neg_mem' a t z h := t.neg_mem (a t z h)

lemma base (r : J → E) (I : Finset J) : S≤join S r I :=
  fun _ b _ k _ => k b

lemma member (S : Subring E) (r : J → E) (h : j∈I) : r j∈join S r I :=
  fun _ _ v => v j h

lemma join_le (s : S≤T) (w : ∀ j∈I, r j∈T) : join S r I≤T :=
  fun _ m => m T s w

lemma join_empty (S : Subring E) (r : J → E) : join S r ∅=S :=
  le_antisymm (join_le le_rfl (by simp)) (base _ _)

lemma join_insert [DecidableEq J] (I : Finset J) (h : r i*r i∈S) :
    join S r (insert i I)=root (join S r I) (r i) (base r I h) := by
  apply le_antisymm
  · apply join_le (fun _ x => old_mem _ (base _ _ x))
    intro j l
    rcases Finset.mem_insert.mp l with rfl|k
    · exact adjoined _
    · exact old_mem _ (member _ _ k)
  · apply root_le (join_le (base _ _) ?_) (member _ _ (Finset.mem_insert_self _ _))
    exact fun j h => member _ _ (Finset.mem_insert_of_mem h)

end
end Three.Branch
