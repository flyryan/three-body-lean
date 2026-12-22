import TurnThreeLaw

/-! The three readings are additive under products and subtract under quotients. -/
namespace Three.TurnThree
noncomputable section
open TurnField TurnRead TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


variable (l : Law D) (s : Law Z) (n : x≠0) (m : y≠0)
include l s n m

theorem Interp.mul (i : Interp φ D Z A P Q R e f x) (j : Interp φ D Z A P Q R e f y) :
    Interp φ D Z A P Q R e f (x*y) := by
  obtain ⟨a,b,c,v,h,r,t,u,g⟩:=i
  obtain ⟨o,p,q,w,k,r',t',u',g'⟩:=j
  unfold Interp
  rw [product s n m,product (IsoResidue.law l s) n m,s.add,g,g']
  refine ⟨a+o,b+p,c+q,v+w,by rw [l.add,h,k,add_zero],r.add r',t.add t',u.add u',?_⟩
  simp only [map_sub,map_add]
  ring

theorem Interp.div (i : Interp φ D Z A P Q R e f x) (j : Interp φ D Z A P Q R e f y) :
    Interp φ D Z A P Q R e f (x/y) := by
  obtain ⟨a,b,c,v,h,r,t,u,g⟩:=i
  obtain ⟨o,p,q,w,k,r',t',u',g'⟩:=j
  unfold Interp
  rw [quot s n m,quot (IsoResidue.law l s) n m,s.sub,g,g']
  refine ⟨a-o,b-p,c-q,v-w,by rw [l.sub,h,k,sub_zero],r.sub r',t.sub t',u.sub u',?_⟩
  simp only [map_sub]
  ring

end
end Three.TurnThree
