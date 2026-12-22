import BranchParameter

/-! Lift the reduced parameter, choosing the order of the roots at each prime. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}
variable [CharZero E] {σ : J → E →+* E} (f : Roots S r σ)
include f


lemma unbranched (a : Parameter S u) (w : ∀ j∈I, (r j*r j)⁻¹∈S) :
    Parameter (join S r I) u := by
  classical
  induction I using Finset.induction_on with
  | empty => rwa [join_empty]
  | @insert i I k ih =>
    rw [join_insert I (f.sq i)]
    have z := ih (fun j e => w j (Finset.mem_insert_of_mem e))
    exact z.unit_ext _ (f.ne i) (separate f k)
      (base r I (w _ (Finset.mem_insert_self _ _)))

lemma branched (h : i∈I) (a : Parameter S (r i*r i))
    (w : ∀ j∈I, j≠i → (r j*r j)⁻¹∈S) : Parameter (join S r I) (r i) := by
  classical
  have c := unbranched f (I:=I.erase i) a
    (fun j l => w j (Finset.mem_erase.mp l).2 (Finset.mem_erase.mp l).1)
  have t := c.branch (separate f (Finset.notMem_erase i I))
  rw [←join_insert (I.erase i) (f.sq i),Finset.insert_erase h] at t
  exact t

lemma branch_down (h : i∈I) (k : x∈S) (l : Multiple (join S r I) (r i) x) :
    Multiple S (r i*r i) x := by
  classical
  have t : join S r I=root (join S r (I.erase i)) (r i) (base _ _ (f.sq i)) := by
    rw [←join_insert (I.erase i) (f.sq i),Finset.insert_erase h]
  rw [t] at l
  obtain ⟨a,m,e⟩ := divide_branch _ (separate f (Finset.notMem_erase i I))
    (base _ _ k) l
  refine ⟨a,descend f m ?_,e⟩
  intro j
  have d := congrArg (σ j) e
  rw [f.fix j x k,map_mul,f.fix j _ (f.sq i)] at d
  exact mul_left_cancel₀ (mul_ne_zero (f.ne i) (f.ne i)) (d.symm.trans e)

end
end Three.Branch
