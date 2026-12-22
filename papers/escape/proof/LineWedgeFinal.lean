import LineWedgeRecover

/-! Any derivative-stable subfield containing the gap and force functions contains both velocities' auxiliary coordinates. -/
namespace Three.LineWedge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {a b c : K}
  {s x A B : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem inside {F P : E} (l : Law D) (r : LineValue.System D x A B F P)
    (v : wedge D P F≠0) {T : Subfield E}
    (h : ∀ y∈T, D y∈T) (u : x∈T) (m : F∈T) (n : P∈T) : A∈T ∧ B∈T := by
  have q : ratio D x∈T := T.div_mem (h x u) u
  have g : B∈T := by
    rw [recover l r v]
    exact T.div_mem (T.sub_mem m (T.mul_mem n q)) (T.sub_mem (h _ q) (T.pow_mem q _))
  exact ⟨by rw [r.factor];exact T.mul_mem q g,g⟩

theorem pair (m : Param i s j) (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (n : b+c≠0) (h : a+b+c≠0)
    (r : LineValue.System D x A B (LineBalance.first (i a) (i b) (i c) s)
      (turn (i a) (i b) (i c) s)) (S : IntermediateField j.fieldRange E)
    [FiniteDimensional j.fieldRange S] (u : x∈S) : A∈S ∧ B∈S := by
  obtain ⟨U,_,_,_,k⟩ := LineAdjoin.restrict S m l d f
  let T := S.toSubfield
  have kept : ∀ y∈T, D y∈T := by
    intro y v
    rw [show D y=LineAdjoin.embedding S (U ⟨y,v⟩) from k ⟨y,v⟩]
    exact (U ⟨y,v⟩).property
  have z : s∈T := S.algebraMap_mem (⟨s,⟨_,m.var⟩⟩ : j.fieldRange)
  have y (p : K) : i p∈T := S.algebraMap_mem (⟨i p,⟨_,m.base p⟩⟩ : j.fieldRange)
  have v : 1+s∈T := T.add_mem T.one_mem z
  have o : Δ s∈T := T.sub_mem (T.div_mem T.one_mem (T.pow_mem z _))
    (T.div_mem T.one_mem (T.pow_mem v _))
  have e : LineBalance.first (i a) (i b) (i c) s∈T :=
    T.add_mem (T.neg_mem (T.add_mem (y a) (y b))) (T.mul_mem (y c) o)
  have p : LineBalance.second (i a) (i b) (i c) s∈T := T.sub_mem
    (T.sub_mem (y a) (T.div_mem (T.add_mem (y b) (y c)) (T.pow_mem z _)))
    (T.div_mem (y a) (T.pow_mem v _))
  exact inside l r (nonzero l f d n h) kept u e (T.sub_mem p (T.mul_mem z e))

end
end Three.LineWedge
