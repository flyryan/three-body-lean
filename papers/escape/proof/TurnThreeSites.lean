import TurnThreeProducts

/-! Constant factors and factors regular at three chosen places. -/
namespace Three.TurnThree
noncomputable section
open TurnField TurnRead TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


theorem angular (l : Law D) (s : Law Z) (u : ∀ z,D (Z z)=Z (D z))
    (za : Z A=0) (k : Z x=0) (h : x≠0) : Interp φ D Z A P Q R e f x := by
  have v : ratio Z x=0:=by rw [ratio,k,zero_div]
  have z : Z (IsoResidue.along D Z A x)=0 := by
    rw [IsoResidue.along,k,mul_zero,s.sub,s.zero,prodD s,za,zero_mul,←u,k,l.zero,
      mul_zero,add_zero,sub_zero]
  apply same (a:=0)
  · exact ⟨0,l.zero,by rw [ratio,IsoRatio.quotient s h,z,k,zero_div,mul_zero,zero_div,sub_zero,mul_zero]⟩
  all_goals rw [v];exact at_zero (Point.zero _)

theorem closure (t : Board φ ψ D Z δ d) (z : Z A=0) :
    TurnPrime.Products ψ (Interp φ D Z A P Q R e f) := by
  refine ⟨?_,fun n m =>Interp.mul t.original.dx t.original.dy n m,fun n m =>Interp.div t.original.dx t.original.dy n m⟩
  intro a n
  exact angular t.original.dx t.original.dy (TurnField.commute t.original) z
    (t.other.fixed a) ((map_ne_zero_iff _ t.other.inj).mpr (C_ne_zero.mpr n))

structure Sites (φ : (FieldOf K)[X] →+* E) (A : E) (P Q R : Point (FieldOf K) E) : Prop where
  first : TurnRead.Face φ A P
  second : TurnRead.Face φ A Q
  third : TurnRead.Face φ A R

theorem general [CharZero K] [CharZero E] (t : Board φ ψ D Z δ d) (z : Z A=0)
    (u : Sites φ A P Q R) (m : p.Monic) (k : TurnMonic.Normal ψ D Z A p) :
    Interp φ D Z A P Q R e f (ψ p) :=
  same k.split (common t u.first z m k) (common t u.second z m k) (common t u.third z m k)

end
end Three.TurnThree
