import LineBranchSites

/-! Simultaneous local consequences of one list of differential equations. -/
namespace Three.LineBranch
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x A B : E} {i : K →+* E} {a b c : K}
  {X U F : Fin (n+1) → E}


structure Ends (i : K →+* E) (D : E → E) (s : E) (a b c : K)
    (F : Fin (n+1) → E) (w : ℚ) : Prop where
  side : ∃ P : LineValue.Point K E, P.i=i ∧ Side P D s F b c
  reverse : ∃ P : LineValue.Point K E, P.i=i ∧
    Side P (reverseD D s) s⁻¹ (fun j => F j/s) b a
  far : ∃ P : LineValue.Point K E, P.i=i ∧ Far P D s F a b c w
  rest : ∀ y : K, y≠0 → 1+y≠0 → ∃ P : LineValue.Point K E,
    P.i=i ∧ Value P s y ∧ ∀ j, F j∈P.S

theorem ListEq.ends (r : ListEq i D s a b c X U F) (t : Charts i D s)
    (h : Weights a b c) : ∃ w, Ends i D s a b c F w := by
  obtain ⟨P,e,p⟩ := t.place 0
  obtain ⟨Q,g,v⟩ := t.back
  obtain ⟨R,j,u⟩ := t.place (-1)
  rw [map_zero,sub_zero] at p
  rw [map_neg,map_one,sub_neg_eq_add,add_comm s] at u
  obtain ⟨w,o⟩ := far (show ListEq R.i D s a b c X U F by rwa [j]) t.law t.step t.nonzero u h.ac
  refine ⟨w,⟨P,e,side (X:=X) (U:=U) (a:=a) (by rw [e];exact r) t.law t.step p h.bc h.one⟩,⟨Q,g,?_⟩,
    ⟨R,j,o⟩,r.regular t⟩
  have a' := r.reverse t
  rw [←g] at a'
  exact side a' (reverse_law t.law s) (reverse_step t.law t.step t.nonzero) v
    (by rw [add_comm];exact h.ab) h.two

end
end Three.LineBranch
