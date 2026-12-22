import TurnMonicFinal

/-! Evaluate first at an angular place, then at infinite scale. -/
namespace Three.TurnRead
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {p : (FieldOf K)[X]} {b : FieldOf K} {x y A : E} {a r : K}


def Reads (P : Point (FieldOf K) E) (x : E) (a : K) :=
  ∃ u, Value P x u ∧ limit (put K) u a

theorem at_scalar (h : Value P x (scalar K a)) : Reads P x a :=
  ⟨_,h,limit.scalar _ _⟩

theorem at_zero (h : Value P x 0) : Reads P x 0 :=
  at_scalar (by rw [map_zero];exact h)

theorem at_one (h : Value P x 1) : Reads P x 1 :=
  at_scalar (by rw [map_one];exact h)

theorem Reads.add (h : Reads P x a) (l : Reads P y r) : Reads P (x+y) (a+r) := by
  obtain ⟨u,i,j⟩:=h
  obtain ⟨v,m,n⟩:=l
  exact ⟨_,i.add m,j.add n⟩

theorem Reads.sub (h : Reads P x a) (l : Reads P y r) : Reads P (x-y) (a-r) := by
  obtain ⟨u,i,j⟩:=h
  obtain ⟨v,m,n⟩:=l
  exact ⟨_,i.sub m,j.sub n⟩

theorem Reads.vanish (h : Reads P x a) (g : Value P x 0) : a=0 := by
  obtain ⟨u,i,j⟩:=h
  rw [i.unique g] at j
  have l:=limit.unique (parameter K).inj (show (0:FieldOf K) ∈ (put K).range from ⟨0,map_zero _⟩) j
  exact (map_eq_zero_iff _ (scalar K).injective).mp l.symm

def Face (φ : (FieldOf K)[X] →+* E) (A : E) (P : Point (FieldOf K) E) :=
  P.i=φ.comp C ∧ ∃ a:K,a≠0 ∧ Value P A (scalar K a)

end
end Three.TurnRead
