import OvalFibers

/-! The algebraic hull of an ordinary middle arc has a complete velocity ellipse at every position with positive kinetic energy. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler Stretch Axial Oval
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


theorem velocity_ellipse (l : m.angular (p s) (v s)=0)
    (k : (cartEquations (arc I p v)).height=(positionEquations (arc I p v)).height+5) :
    let T := hull m (p s,v s)
    ∃ t w, FixedAxes m T t w ∧ ∀ q u : Triple, (q,u)∈T →
      (∀ z : Triple, (q,z)∈T ↔ m.Centered z ∧ m.kinetic z=m.kinetic u ∧ Along t w z.pair) ∧
      (q,back m u)∈T ∧
      ((u.pair=0 ∧ ∀ z, (q,z)∈T ↔ z=u) ∨ (u.pair≠0 ∧ Oval.Full T q)) := by
  dsimp only
  have e := at_level c j (holds j)
  have y := level e
  have g := closed e
  have b := cart_prime e
  obtain ⟨i,z⟩ := (middle_case (at_level c j) (arc_prime c j) k).1
  have n : ¬algebraicRates (arc I p v) := fun h => z (h i)
  have d := free_hull c j n
  have a := (middle_axes c j l k).1
  obtain ⟨t,w,f⟩ := framed c j l n (by rw [a];norm_num)
  refine ⟨t,w,f,?_⟩
  intro q u h
  have r (v) := onFixed (v:=v) y b f d g h
  refine ⟨r,Oval.reverse y b (axesOf y f) d g h,?_⟩
  by_cases m₀ : u.pair=0
  · exact Or.inl ⟨m₀,Oval.still y h m₀⟩
  exact Or.inr ⟨m₀,continuum (t:=t) (y h).1.2.2 m₀ f.active
    (fun v j k e => (r v).mpr ⟨j,k,e⟩)⟩

end
end Three.RealPhase.Data.Trace
