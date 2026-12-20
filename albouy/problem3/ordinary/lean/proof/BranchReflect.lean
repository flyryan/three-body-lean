import BranchJoin

/-! A sign reversal separates one root from all the others. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


structure Roots (S : Subring E) (r : J → E) (σ : J → E →+* E) : Prop where
  sq : ∀ i, r i*r i∈S
  ne : ∀ i, r i≠0
  fix : ∀ i, ∀ a∈S, σ i a=a
  neg : ∀ i, σ i (r i)= -r i
  other : ∀ i j, i≠j → σ i (r j)=r j

variable {σ : J → E →+* E} (f : Roots S r σ)
include f

lemma fixed_subset (k : i∉I) : ∀ a∈join S r I, σ i a=a := by
  have l : join S r I≤(σ i).eqLocus (RingHom.id E) :=
    join_le (fun a h => f.fix i a h) (fun j m => f.other i j (fun e => k (e.symm ▸ m)))
  exact fun _ h => l h

lemma signed_subset (i : J) (l : x∈join S r I) : σ i x∈join S r I := by
  let T := join S r I
  have m : T≤T.comap (σ i) := by
    apply join_le
    · intro a h
      change σ i a∈T
      rw [f.fix i a h]
      exact base r I h
    · intro j h
      change σ i (r j)∈T
      by_cases e : i=j
      · rw [e,f.neg]
        exact T.neg_mem (member _ _ h)
      · rw [f.other i j e]
        exact member _ _ h
  exact m l

lemma separate [CharZero E] (k : i∉I) : Separate (join S r I) (r i) := by
  intro a h b v e
  have t := congrArg (σ i) e
  rw [map_add,map_mul,map_zero,f.neg,fixed_subset f k a h,fixed_subset f k b v] at t
  apply mul_right_cancel₀ (f.ne i)
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination e-t

theorem descend [CharZero E] (k : x∈join S r I) (l : ∀ i, σ i x=x) : x∈S := by
  classical
  induction I using Finset.induction_on with
  | empty => rwa [join_empty] at k
  | @insert i I a ih =>
    rw [join_insert I (f.sq i)] at k
    exact ih (drop_root k (fixed_subset f a) (f.neg i) (l i))

end
end Three.Branch
