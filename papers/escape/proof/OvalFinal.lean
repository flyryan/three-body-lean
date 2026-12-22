import OvalArc

/-! The velocity choices at existing positions in all preserved zero-spin families of relative height five. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction Stretch Axial Oval
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


theorem middle_fibers (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u₀ : m.Persists S) (c : m.algebraicOnEnergy h S)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    (∀ q u, (q,u)∈S → (q,back m u)∈S) ∧
    (∀ q u, (q,u)∈S →
      (u.pair=0 ∧ ∀ v, (q,v)∈S ↔ v=u) ∨
      (u.pair≠0 ∧ area (q,u)=0 ∧ m.isosceles S ∧ PairOnly m S q u) ∨
      (u.pair≠0 ∧ Oval.Full S q)) ∧
    ((Ruler.Fixed S ∧ ∀ q u v : Triple, (q,u)∈S →
      ((q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧ OnLine (q,u) v.pair)) ∨
    (∃ t, Match m t S ∧ (∃ r∈S, area r≠0) ∧ ∀ q u v : Triple, (q,u)∈S → area (q,u)≠0 →
      ((q,v)∈S ↔ m.Centered v ∧ m.kinetic v=m.kinetic u ∧
      B t q.pair ×₃ B t v.pair=0 ∧ Axial.H t q.pair ×₃ Axial.H t v.pair=0))) := by
  obtain ⟨i,e⟩ := (middle_case s p k).1
  have n : ¬algebraicRates S := fun g => e (g i)
  obtain ⟨t,a,_⟩ := available s p u₀ ((middle_complete s p c k).mp u₀).1
  refine ⟨fun _ _ h => Oval.reverse s p a n c h,?_,?_⟩
  · intro q v h
    by_cases f : Ruler.Straight S
    · by_cases j : v.pair=0
      · exact Or.inl ⟨j,Oval.still s h j⟩
      have g := f.fixed s (first_order (fun _ l => (s l).1) u₀)
      exact Or.inr (Or.inr ⟨j,straight_full s p g n c h j⟩)
    obtain ⟨t,b⟩ := Axial.choose.mp (((middle_complete s p c k).mp u₀).1.resolve_left f)
    have g : ∃ r∈S, area r≠0 := by by_contra! l;exact f l
    rcases (fiber s p (Stretch.axes g s b) n c h).2 with j|⟨w,z,_,r⟩|j
    · exact Or.inl j
    · have y : area (q,v)=0 := Classical.byContradiction (fun l => both l t true z)
      exact Or.inr (Or.inl ⟨w,y,Axial.choose.mpr ⟨t,b⟩,r⟩)
    exact Or.inr (Or.inr j)
  rcases (middle_geometry s p c k).mp u₀ with j|⟨b,t,f,_⟩
  · exact Or.inl ⟨j.1,fun _ _ _ h => onLine s p j.1 n c h⟩
  exact Or.inr ⟨t,f,b,fun _ _ _ h y => onTriangle s p f n c h y⟩

end
end Three.RealPhase.Data
