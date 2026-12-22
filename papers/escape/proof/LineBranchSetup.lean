import LineBranchReverse

/-! Precise chart assumptions on a single list of shape equations. -/
namespace Three.LineBranch
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x A B : E} {i : K →+* E} {a b c : K}
  {X U F : Fin (n+1) → E}


/-- Ordinary valuation coordinates at all finite directions, and at infinity. -/
structure Charts (i : K →+* E) (D : E → E) (s : E) : Prop where
  law : Law D
  fixed : ∀ k, D (i k)=0
  step : D s=1
  place : ∀ t : K, ∃ P : LineValue.Point K E,
    P.i=i ∧ Data P (logD D (s-i t)) (s-i t)
  back : ∃ P : LineValue.Point K E,
    P.i=i ∧ Data P (logD (reverseD D s) s⁻¹) s⁻¹

def ListEq (i : K →+* E) (D : E → E) (s : E) (a b c : K)
    (X U F : Fin (n+1) → E) :=
  ∀ j, LineValue.System D (X j) (U j) (F j) (LineBalance.first (i a) (i b) (i c) s)
      (turn (i a) (i b) (i c) s)

/-- These hypotheses hold in any characteristic-zero field for positive real masses. -/
structure Weights (a b c : K) : Prop where
  left : a≠0
  middle : b≠0
  right : c≠0
  ab : a+b≠0
  ac : a+c≠0
  bc : b+c≠0
  all : a+b+c≠0
  one : 14*a+5*(b+c)≠0
  two : 14*c+5*(b+a)≠0

omit [CharZero K] [CharZero E] in
theorem Charts.different (t : Charts i D s) (r : K) : s-i r ≠ 0 := by
  obtain ⟨_,_,u⟩ := t.place r
  exact u.nz

omit [CharZero K] [CharZero E] in
theorem Charts.nonzero (t : Charts i D s) : s≠0 := by simpa using t.different 0

omit [CharZero K] [CharZero E] in
theorem Charts.next (t : Charts i D s) : 1+s≠0 := by
  simpa only [map_neg,map_one,sub_neg_eq_add,add_comm s] using t.different (-1)

omit [CharZero K] [CharZero E] in
theorem ListEq.reverse (r : ListEq i D s a b c X U F) (t : Charts i D s) :
    ListEq i (reverseD D s) s⁻¹ c b a (fun j => s*X j) (fun j => -(F j)-s*U j)
      (fun j => F j/s) :=
  fun j => reverse_system t.law t.step t.nonzero t.next (r j)

end
end Three.LineBranch
