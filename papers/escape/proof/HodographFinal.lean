import HodographLink

/-! Specialize any Kepler motion to a compatible bearing and velocity, fixing every constant of motion. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


theorem land [LinearOrder E] [IsStrictOrderedRing E]
    (a : Motion D k R N U H) (b : Anchor D k N U H n v)
    (f : ∀ r, D (c r)=0) :
    ∃ l : Place.Link c c, (∀ z, D z=0 → l.rel z z) ∧ l.vec N n ∧ l.vec U v := by
  obtain ⟨s,y,z⟩ := b.parameter a
  obtain ⟨l,u,t⟩ := Place.freely (c:=c) ⟨a.law,f⟩ z 0
  have g : l.vec n n := fun i => u _ (congrFun b.held i)
  have j : l.vec H H := fun i => u _ (congrFun a.constant i)
  have i := read_normal a b y (u _ a.parameter) t j g a.mass
  have r := l.scale t (l.sum i g)
  rw [zero_smul,←y] at r
  have w : l.vec v v := fun i => u _ (congrFun b.still i)
  have e := l.sum r w
  rw [sub_add_cancel,zero_add] at e
  exact ⟨l,u,i,e⟩

theorem recover_size [CharZero E] (a : k≠0) (b : R≠0) (U : V E) :
    U ⋆₃ U-energy k R U≠0 ∧ 2*k/(U ⋆₃ U-energy k R U)=R := by
  rw [energy,sub_sub_cancel]
  exact ⟨div_ne_zero (mul_ne_zero two_ne_zero a) b,by field_simp⟩

end
end Three.Hodograph
