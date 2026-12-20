import AngularGapReduce

/-! A single scalar cannot control all velocity changes unless every change is zero. -/
namespace Three.AngularGap
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV Charted
variable {E : Type} [Field E] [CharZero E] {P : Body E} {B : Subfield E} {F : E → E}


open RealPhase.Fibre

def Still (P : Body E) (F Z : E → E) : Prop :=
  Z (F P.x)=0 ∧ Z (F P.r)=0 ∧ Z (F P.y)=0 ∧ Z (F P.d)=0

/-- If every change fixing a scalar also fixes the four velocities,
then every change fixing the positions already fixes the velocities. -/
theorem single (s : Planar P B F) (M : Parametric P B) (t : E)
    (controls : ∀ Z, Law Z → Holds P B Z → Z t=0 → Still P F Z) :
    ∀ Z, Law Z → Holds P B Z → Still P F Z := by
  rcases alternative s M with free|zero
  · obtain ⟨A,a,ha,x,y⟩ := free 1 0
    obtain ⟨W,b,hb,_,v⟩ := free 0 1
    have n : A t≠0 := fun e => one_ne_zero (x.symm.trans (controls _ a ha e).1)
    let D := fun z => A t*W z-W t*A z
    have d : Law D := (b.scale _).minus (a.scale _)
    have h : Holds P B D := by
      obtain ⟨l,i,j,k,m⟩ := ha
      obtain ⟨q,r,w,u,o⟩ := hb
      refine ⟨fun z e => ?_,?_,?_,?_,?_⟩
      · simp only [D,l z e,q z e,mul_zero,sub_self]
      all_goals simp only [D,i,j,k,m,r,w,u,o,mul_zero,sub_self]
    have c := (controls D d h (by dsimp [D];ring)).2.1
    rw [show D (F P.r)=A t*W (F P.r)-W t*A (F P.r) from rfl,v,y,mul_one,mul_zero,sub_zero] at c
    exact (n c).elim
  exact zero

end
end Three.AngularGap
