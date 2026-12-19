import TraceFlat

/-! A fifth independent equation is impossible for a single ordinary
motion. At zero angular momentum a seventh is impossible as well.
These assertions concern identities on a nonempty open time interval. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {r : Snapshot}
    {h : ℝ} {ℓ : V ℝ}

theorem hull_zero (k : r∈m.shell h 0) :
    (cartEquations (hull m r)).height=6 ∨ 8≤(cartEquations (hull m r)).height :=
  fixed_gap (level k) (cart_prime k) (persistent m r) (in_plane k)

theorem hull_nonzero (k : r∈m.shell h ℓ) (l : ℓ≠0) :
    (hull m r=m.shell h ℓ ∧ (cartEquations (hull m r)).height=4) ∨
      6≤(cartEquations (hull m r)).height := by
  rcases (level k).eq_or_ssubset with e|d
  · exact .inl ⟨e,by rw [e];exact (m.shell_real _ _).2.2.2.2⟩
  exact .inr (closed_six d l (persistent m r) (closed k))

variable (c : m.CartesianMotion I p v) (j : s∈I)
include c j

theorem arc_zero (l : m.angular (p s) (v s)=0) :
    onePlane (arc I p v) ∧
    ((cartEquations (arc I p v)).height=6 ∨ 8≤(cartEquations (arc I p v)).height) := by
  have k : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨valid c _ (holds j),rfl,l⟩
  obtain ⟨n,u,w⟩ := in_plane k
  refine ⟨⟨n,u,fun _ b => w _ (contains_arc c j b)⟩,?_⟩
  rw [(same_equations c j).1]
  exact hull_zero k

theorem arc_nonzero (l : m.angular (p s) (v s)≠0) :
    (cartEquations (arc I p v)=
      cartEquations (m.shell (m.energy (p s) (v s)) (m.angular (p s) (v s))) ∧
      (cartEquations (arc I p v)).height=4) ∨ 6≤(cartEquations (arc I p v)).height := by
  rw [(same_equations c j).1]
  rcases hull_nonzero (at_level c j (holds j)) l with ⟨e,a⟩ | b
  · exact Or.inl ⟨congrArg cartEquations e,a⟩
  exact Or.inr b

theorem arc_gap :
    (cartEquations (arc I p v)).height=4 ∨ 6≤(cartEquations (arc I p v)).height := by
  by_cases l : m.angular (p s) (v s)=0
  · right
    rcases (arc_zero c j l).2 with e|g
    · exact e.ge
    exact le_trans (by norm_num : (6:ℕ∞)≤8) g
  exact (arc_nonzero c j l).imp And.right id

theorem no_fifth : (cartEquations (arc I p v)).height≠5 := by
  intro t
  have k := arc_gap c j
  rw [t] at k
  norm_num at k

theorem no_seventh (l : m.angular (p s) (v s)=0) :
    (cartEquations (arc I p v)).height≠7 := by
  intro t
  have k := (arc_zero c j l).2
  rw [t] at k
  norm_num at k

end
end Three.RealPhase.Data.Trace
