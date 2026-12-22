import ImpulseSpanFamily

/-! One continuous family of position shapes contains both test cases. -/
namespace Three.ImpulseSpan
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge ImpulseSieve
variable {q v : Point} {e f : Edge} {m : Data} {u : ℝ}

def ratio (m : Data) (e : Edge) (u : ℝ) :=
  (shift (PathForce.A m) e (points u,speeds))^2 /
    height (PathForce.A m) e (points u,speeds)

theorem ratios (m : Data) (hu : 0 < u) :
    ratio m .x u = 2/9 ∧ ratio m .z u = 5329/171 := by
  obtain ⟨p,_,r⟩ := skews u
  obtain ⟨a,_,c⟩ := areas u
  obtain ⟨x,_,z⟩ := speed_values
  have g (e : Edge) := load_ne nonzero (torque_ne m e)
  constructor
  · rw [ratio,offset nonzero (torque_ne m .x), width nonzero (torque_ne m .x),p,a,x]
    have k := g .x
    field_simp
    ring
  · rw [ratio,offset nonzero (torque_ne m .z), width nonzero (torque_ne m .z),r,c,z]
    have k := g .z
    field_simp
    ring

/-- The first and third shifts are negative. To distinguish them, use their
squared shifts divided by the respective heights. -/
theorem eligible (m : Data) (hu : 6/7 ≤ u) : Eligible m (points u,speeds) := by
  have h : 0 < u := by linarith
  refine ⟨nonzero,fun e => positive_height nonzero (torque_ne m e) (separated h e),
    factors_pos m,?_,ImpulseBridge.force m nonzero⟩
  intro e f j
  obtain ⟨a,b,c⟩ := offsets m hu
  have t := ne_of_lt (lt_of_lt_of_le a b)
  have w := ne_of_lt (lt_of_lt_of_le c b)
  have l : ratio m .x u ≠ ratio m .z u := by
    rw [(ratios m h).1,(ratios m h).2]
    norm_num
  unfold ratio at l
  change shift (PathForce.A m) e (points u,speeds) ≠ shift (PathForce.A m) f (points u,speeds) ∨
    height (PathForce.A m) e (points u,speeds) ≠ height (PathForce.A m) f (points u,speeds)
  cases e <;> cases f
  · exact False.elim (j rfl)
  · exact Or.inl t
  · by_contra! k
    exact l (by rw [k.1,k.2])
  · exact Or.inl t.symm
  · exact False.elim (j rfl)
  · exact Or.inl w.symm
  · by_contra! k
    exact l (by rw [k.1,k.2])
  · exact Or.inl w
  · exact False.elim (j rfl)

end
end Three.ImpulseSpan
