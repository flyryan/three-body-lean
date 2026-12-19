import FamilyVariable

/-! Even over an exceptional plane, a transverse rotation rules out
a prime of relative height one containing the two plane conditions. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {ω n : V ℝ} {D : Phase → Phase}
  {r : Snapshot} {J : Ideal Phase}

lemma missing (t : T ⊆ m.shell h 0) (b : ¬planeRelation T) (y : ω≠0) :
    Frame.dot ω normalXY∉equationsOf T := by
  intro l
  apply b
  apply Trace.longitude y
  intro z k
  have g := l _ (Set.mem_image_of_mem _ k)
  rwa [Frame.read_dot (t k).1,read_area (t k).1] at g

lemma fixed_eq (t : T ⊆ m.shell h 0) (w : n≠0) (v : ω ⋆₃ n=0) :
    Frame.dot ω normalXY∈equationsOf (flat T n) := by
  rintro _ ⟨x,k,rfl⟩
  obtain ⟨c,l⟩ := Restriction.parallel w k.2
  rw [Frame.read_dot (t k.1).1,read_area (t k.1).1,l,dot_mul,v,mul_zero]

theorem two_drop (E : Enlargement m h S T 2) (a : axial m T (area r))
    (k : r∈S) (w : area r≠0) (j : J.IsPrime)
    (u : equationsOf (flat T (area r))≤J) (v : J≤equationsOf S) :
    (equationsOf T).height+2≤J.height := by
  have t := E.family.level
  have q := (same_prime t).mp E.family.prime
  obtain ⟨y,l,z,D,b,g⟩ := a
  let U := core b.change.law J
  have p : U.IsPrime := core_prime sc _ j
  have e : equationsOf T<U := by
    refine lt_of_le_not_ge (maximal b.change.law ((antitone
      (S:=flat T (area r)) (fun _ i => i.1)).trans u) g) ?_
    intro h
    apply missing t E.free l
    apply h
    exact core_fixed b.change.law
      (by rw [b.turns_dot (Directions.spin_normal b),dot_cycle,cross_self,zero_dot])
      (u (fixed_eq t w z))
  have d : U<J := by
    apply proper_core b.change.law (u (fixed_eq t w (cross_dot_r y _)))
    intro x
    have h := v x _ (Set.mem_image_of_mem _ k)
    have o := (t (E.contains k)).1
    rw [b.read_turn o (Directions.spin_normal b),read_area o] at h
    exact (norm_positive (Trace.orthogonal_cross l w z)).ne' h
  rw [show (2:ℕ∞)=1+1 by norm_num,←add_assoc]
  exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime e) _).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime d)

end
end Three.RealPhase.Data.Family
