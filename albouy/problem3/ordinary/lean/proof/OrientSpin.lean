import OrientMirror

/-! Reflecting all three particles gives a bijection of joint levels, including opposite angular vectors. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


def axial (n x : V ℝ) := -mirror n x

theorem angular (m : Data) (h : n ≠ 0) (p v : Triple) :
    m.angular (swap n p) (swap n v) = axial n (m.angular p v) := by
  simp only [Data.angular,SpanSpace.swap,exterior h,axial,
    mirror_add,mirror_smul,smul_neg]
  abel

theorem level (h : n ≠ 0) (u : z ∈ WeakRank.level m r) :
    SpanSpace.flip n z ∈ WeakRank.level m (SpanSpace.flip n r) := by
  refine ⟨SpanSpace.valid n u.1,?_,?_⟩
  · simp only [SpanSpace.flip,SpanSpace.energy,u.2.1]
  simp only [SpanSpace.flip,angular m h,u.2.2]

theorem back (h : n ≠ 0) (u : z ∈ WeakRank.level m (SpanSpace.flip n r)) :
    SpanSpace.flip n z ∈ WeakRank.level m r := by
  have e := level h u
  rwa [undo_state] at e

theorem match_axis (a : x ⋆₃ x = y ⋆₃ y) :
    ∃ n : V ℝ, n ≠ 0 ∧ axial n x = y := by
  by_cases f : x+y=0
  · obtain ⟨n,h,t⟩ := perpendicular x
    refine ⟨n,h,?_⟩
    rw [axial,mirror,t,mul_zero,zero_div,zero_smul,sub_zero]
    exact neg_eq_of_add_eq_zero_right f
  have k : 2*((x+y) ⋆₃ x)=(x+y) ⋆₃ (x+y) := by
    rw [dot_add,add_dot,add_dot,a,dot_comm y x]
    ring
  refine ⟨x+y,f,?_⟩
  rw [axial,mirror,k,div_self (norm_positive f).ne',one_smul]
  abel

end
end Three.Orient
