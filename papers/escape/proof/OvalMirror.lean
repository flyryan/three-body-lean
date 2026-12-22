import OvalLine

/-! Regular mirror fibers are complete. At alignment each realized crossing direction gives its entire ellipse. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


theorem onTriangle (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (f : Match m t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (l : area (q,u)≠0) :
    (q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧
      B t q.pair ×₃ B t v.pair=0 ∧ Axial.H t q.pair ×₃ Axial.H t v.pair=0 := by
  rw [onActive s p (axes ⟨_,i,l⟩ s f) n c i (both l t)]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun g => ⟨g false,g true⟩,fun g j => by cases j;exact g.1;exact g.2⟩

theorem onCrossing (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (f : Match m t S) (b : ∃ r∈S, area r≠0)
    (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (x : m.Centered v) (k : m.kinetic v=m.kinetic u)
    (g : B t q.pair ×₃ B t v.pair=0)
    (w : ∃ z : ℝ, Axial.H t v.pair=z • Axial.H t u.pair) : (q,v)∈S := by
  obtain ⟨z,y⟩ := w
  obtain ⟨d,e⟩ := tilt_real (base_ne (s i).1 t) g
  refine mix s p (axes b s f) n c i ?_ x k
  rintro (_|_)
  · exact ⟨d,0,by rw [zero_smul,add_zero];exact e⟩
  exact ⟨0,z,by rw [zero_smul,zero_add];exact y⟩

theorem throughMidpoint (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (f : Match m t S) (b : ∃ r∈S, area r≠0)
    (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (h₀ : Axial.H t u.pair≠0)
    (x : m.Centered v) (k : m.kinetic v=m.kinetic u)
    (g : B t q.pair ×₃ B t v.pair=0)
    (w : Axial.H t u.pair ×₃ Axial.H t v.pair=0) : (q,v)∈S :=
  onCrossing s p f b n c i x k g (tilt_real h₀ w)

end
end Three.Oval
