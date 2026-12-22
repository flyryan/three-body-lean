import TurnTestCover

/-! The recurrence is impossible if the pole conditions hold. No energy irreducibility hypothesis. -/
namespace Three.TurnTest
noncomputable section
open TurnField TurnRead TurnThree TurnEnergy IsoGlobal TurnSplit TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b r s : FieldOf K} {q A H U L x : E} {k β : FieldOf K} {N : ℕ} {c : ℕ → E} {F : Point (FieldOf K) E → Prop}


def reads_zero (φ : (FieldOf K)[X] →+* E) (Z : E → E) (A x : E) (P : Point (FieldOf K) E) :=
  TurnRead.Face φ A P ∧ Value P (ratio Z x) 0

structure Diagram (φ ψ : (FieldOf K)[X] →+* E) (Z : E → E)
    (A H q x : E) (h g b k β : FieldOf K) : Prop where
  valid : Z A=0
  nonzero : A≠0
  gap : q≠0
  wall : β≠0
  numerator : H*(ψ X)^2=ψ (curve h g b)
  first : ψ (C h)=φ (C k)
  last : q^2*ψ (C b)=φ (C β)
  view : TurnSplit.Positions φ (reads_zero φ Z A x) (q*ψ X) (q*ψ (C g))

theorem separate (t : Board φ ψ D Z δ d) (l : Diagram φ ψ Z A H q x h g b k β)
    (hn : H≠0) (r : x≠0) (v : D L=H*ratio (IsoResidue.along D Z A) x) :
    Separated D Z A x := by
  obtain ⟨P,Q,R,⟨i,f⟩,⟨j,a⟩,⟨m,y⟩,w⟩:=energy t l.valid l.gap l.view l.first l.last l.wall
  exact TurnThree.separate t l.valid ⟨i,j,m⟩ l.nonzero hn l.numerator w r v f a y

theorem impossible {V : E} {a : FieldOf K}
    (t : Board φ ψ D Z δ d) (o : Conditions φ D Z A V)
    (f : project Z H=V) (e : IsoResidue.along D Z A H = -D U) (s : Support φ A V H)
    (m : Spot (place t.original 1) D Z A H U V a)
    (y : Spot (place t.original (-1)) D Z A H U V (-a))
    (l : Diagram φ ψ Z A H q (c N) h g b k β)
    (x : a≠0) (n : 0<N) (r : Recurrence D (IsoResidue.along D Z A) H N c) : False := by
  have hn:=m.local_data.pole.ne
  have v:=TurnCritical.first t.original.dx t.original.dy hn e r
  exact TurnProject.impossible t.original o (TurnField.commute t.original) f l.valid e s m y x n r
    (separate t l hn r.last v)

end
end Three.TurnTest
