import TurnReadFinal

/-! A linear identity indexed by three angular readings. -/
namespace Three.TurnThree
noncomputable section
open TurnField TurnRead TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


def Interp (φ : (FieldOf K)[X] →+* E) (D Z : E → E) (A : E) (P Q R : Point (FieldOf K) E)
    (e f x : E) :=
  ∃ (a b c : K) (v : E), D v=0 ∧ Reads P (ratio Z x) a ∧ Reads Q (ratio Z x) b ∧
    Reads R (ratio Z x) c ∧ Z (ratio (IsoResidue.along D Z A) x) =
      D A*v + inside φ (b-a)*e + inside φ (c-a)*f

theorem same (s : Separated D Z A x) (i : Reads P (ratio Z x) a)
    (j : Reads Q (ratio Z x) a) (k : Reads R (ratio Z x) a) :
    Interp φ D Z A P Q R e f x := by
  obtain ⟨v,d,r⟩:=s
  exact ⟨a,a,a,v,d,i,j,k,by rw [r,sub_self,map_zero,zero_mul,zero_mul,add_zero,add_zero]⟩

theorem Interp.finish (r : Interp φ D Z A P Q R e f x)
    (i : Value P (ratio Z x) 0) (j : Value Q (ratio Z x) 0)
    (k : Value R (ratio Z x) 0) : Separated D Z A x := by
  obtain ⟨a,b,c,v,l,t,u,w,g⟩:=r
  rw [t.vanish i,u.vanish j,w.vanish k,sub_self,map_zero,zero_mul,zero_mul,add_zero,add_zero] at g
  exact ⟨v,l,g⟩

theorem quot (l : Law D) (n : x≠0) (m : y≠0) :
    ratio D (x/y)=ratio D x - ratio D y := by
  apply eq_sub_iff_add_eq.mpr
  rw [←product l (div_ne_zero n m) m,div_mul_cancel₀ _ m]

end
end Three.TurnThree
