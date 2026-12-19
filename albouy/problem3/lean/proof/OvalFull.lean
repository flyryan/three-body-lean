import OvalTwo

/-! A velocity fiber has a continuum of members if the position is active or any realized velocity crosses zero altitude. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


theorem manyActive (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (f : u.pair≠0) (l : ∀ j, Axial.axis t j q.pair≠0) :
    Full S q := by
  refine continuum (t:=t) (w:=fun j => Axial.axis t j q.pair) (s i).1.2.2 f l ?_
  intro v h k g
  refine (onActive s p a n c i l).mpr ⟨h,k,?_⟩
  intro j
  obtain ⟨x,y⟩ := g j
  rw [y,cross_scaled,cross_self,smul_zero]

theorem manyCross (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (l : Axial.H t u.pair≠0) : Full S q := by
  let w : Bool → V ℝ := fun j => if j then Axial.H t u.pair else B t q.pair
  have d : ∀ j, w j≠0 := by
    rintro (_|_)
    · exact base_ne (s i).1 t
    exact l
  have f : u.pair≠0 := by
    intro e
    apply l
    rw [e]
    exact zero_axis t true
  refine continuum (t:=t) (s i).1.2.2 f d ?_
  intro v h k g
  refine mix s p a n c i ?_ h k
  rintro (_|_)
  · obtain ⟨b,e⟩ := g false
    exact ⟨b,0,by rw [zero_smul,add_zero];exact e⟩
  obtain ⟨b,e⟩ := g true
  exact ⟨0,b,by rw [zero_smul,zero_add];exact e⟩

end
end Three.Oval
