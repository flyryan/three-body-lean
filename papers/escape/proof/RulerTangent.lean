import RulerConverse

/-! At zero angular momentum, first-order preservation of alignment forces both relative velocities onto the instantaneous line. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


lemma Straight.first (a : Straight S) (v : ∀ r∈S, m.Valid r) (b : tangent S) (i) :
    m.derivative (normalXY i)∈equationsOf S := by
  have e : normalXY i∈equationsOf S := by
    rintro _ ⟨r,k,rfl⟩
    exact congrFun ((read_area (v _ k)).trans (a r k)) i
  rw [←elem_normal] at e ⊢
  exact (tangent_iff v).mp b _ e

theorem Straight.fixed (a : Straight S) (s : S ⊆ m.shell h 0) (b : tangent S) :
    Fixed S := by
  intro r j
  have w : observe (relative r) ∘ (m.derivative ∘ normalXY)=0 :=
    funext fun i => a.first (m:=m) (fun _ l => (s l).1) b i _
      (Set.mem_image_of_mem relative j)
  have v (i) := Trace.line_state (s j) (a r j) w
    (cross_dot_r (unit i) (r.1.b-r.1.a))
  refine ⟨a r j,?_,?_⟩
  · funext i
    change (x r.1.pair ×₃ x r.2.pair) i=0
    rw [←dot_unit (x r.1.pair ×₃ x r.2.pair) i,cycle_dot,←dot_cycle]
    exact (v i).2.2.1
  funext i
  change (x r.1.pair ×₃ y r.2.pair) i=0
  rw [←dot_unit (x r.1.pair ×₃ y r.2.pair) i,cycle_dot,←dot_cycle]
  exact (v i).2.2.2

theorem Straight.classify (a : Straight S) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (c : m.algebraicOnEnergy h S)
    (n : ¬algebraicRates S) : m.Persists S ↔ tangent S :=
  ⟨first_order (fun _ i => (s i).1),fun b => (a.fixed s b).sufficient s p c n b⟩

end
end Three.Ruler
