import SphereVelocity

/-! An instantaneous lineup with nonzero area derivative is detected by the noncollinear states of any preserved set. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


def normalRate (m : Data) (r : Snapshot) :=
  observe (relative r) ∘ (m.derivative ∘ normalXY)

lemma crossing (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C)
    (i : ∀ r∈C, area r≠0 → r∈S) (j : r∈C) (e : area r=0) (a : normalRate m r≠0) :
    r∈S := by
  rw [←Family.equal s c]
  refine ⟨(v j).1,?_⟩
  obtain ⟨t,n⟩ := Function.ne_iff.mp a
  have w : observe (relative r) (m.derivative (normalXY t))≠0 := n
  intro F g
  have p : normalXY t*F∈equationsOf C := by
    rintro _ ⟨x,b,rfl⟩
    rw [map_mul]
    by_cases z : area x=0
    · rw [show observe (relative x) (normalXY t)=0 from
        congrFun ((read_area (v b).1).trans z) t,zero_mul]
    rw [g _ (Set.mem_image_of_mem relative (i x b z)),mul_zero]
  have u := invariant_set (fun _ y => (v y).1) l _ p _ (Set.mem_image_of_mem relative j)
  rw [prodD m.law,map_add,map_mul,map_mul,
    show observe (relative r) (normalXY t)=0 from
      congrFun ((read_area (v j).1).trans e) t,zero_mul,add_zero] at u
  exact (mul_eq_zero.mp u).resolve_left w

lemma fixedLine (k : r∈m.shell h 0) (a : area r=0) (d : normalRate m r=0) :
    Fits m r.1.pair r.2.pair := by
  have v (i) := Trace.line_state k a d (cross_dot_r (Three.unit i) (r.1.b-r.1.a))
  refine Sphere.line m (Ruler.x_ne k.1) a ?_ ?_
  · funext i
    change (Ruler.x r.1.pair ×₃ Ruler.x r.2.pair) i=0
    rw [←dot_unit (Ruler.x r.1.pair ×₃ Ruler.x r.2.pair) i,cycle_dot,←dot_cycle]
    exact (v i).2.2.1
  funext i
  change (Ruler.x r.1.pair ×₃ Ruler.y r.2.pair) i=0
  rw [←dot_unit (Ruler.x r.1.pair ×₃ Ruler.y r.2.pair) i,cycle_dot,←dot_cycle]
  exact (v i).2.2.2

end
end Three.Sphere
