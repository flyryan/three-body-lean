import RadialOrderFactor

/-! Induction on polynomial degree after restriction to the radial direction. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K : Type*} [Field K] {P : Body K} {w : K} {S : Subring K} {J : K → K}
    {D : UV K → UV K} {p f : UV K}


lemma multiplicity {β p f : K[X]} {T : K} {B : K[X] → K[X]} (b : Law B)
    (pr : Prime β) (deg : β.natDegree=2) (rate : B β=C T)
    (e : β*B p=f*p) (n : p≠0) (l : f.natDegree≤1) :
    ∃ m : ℕ, f=C ((m:K)*T) ∧ 2*m≤p.natDegree := by
  induction z : p.natDegree using Nat.strong_induction_on generalizing p f with
  | ind k ih =>
    by_cases s : f=0
    · exact ⟨0,by simp [s],by simp⟩
    have a : ¬β∣f := fun h => by
      have u := natDegree_le_of_dvd h s
      omega
    have w : β∣p := (pr.dvd_or_dvd (show β∣f*p from ⟨B p,e.symm⟩)).resolve_left a
    obtain ⟨u,rfl⟩ := w
    have v := right_ne_zero_of_mul n
    rw [natDegree_mul pr.ne_zero v,deg] at z
    have g : β*B u=(f-C T)*u := by
      apply mul_left_cancel₀ pr.ne_zero
      rw [prodD b,rate] at e
      linear_combination e
    have d : (f-C T).natDegree≤1 :=
      (natDegree_sub_le _ _).trans (max_le l (by simp))
    obtain ⟨m,h,t⟩ := ih u.natDegree (by omega) g v d rfl
    refine ⟨m+1,?_,by omega⟩
    rw [Nat.cast_succ,add_mul,one_mul,map_add,←h,sub_add_cancel]

end
end Three.RadialOrder
