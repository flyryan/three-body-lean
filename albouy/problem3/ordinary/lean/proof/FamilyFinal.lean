import FamilyDense

/-! Ordinary consequences for noncollinear and permanently collinear
prime families. Excess height cannot consist just of a spatial
orientation condition, even without an assumed direction equation. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S T : Set Snapshot}

theorem Envelope.proper_iff (e : Envelope m h S T) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (u : m.Persists S) :
    T ⊂ m.shell h 0 ↔ Family.high S := by
  constructor
  · intro b
    have l : ¬((cartEquations S).height=4 ∨
        ((cartEquations S).height≤6 ∧ planeRelation S)) :=
      fun g => b.ne ((e.whole_iff s p u).mpr g)
    have k := lt_of_le_of_ne (Freedom.four_le s) (fun v => l (.inl v.symm))
    have v : 5≤(cartEquations S).height := (ENat.add_one_le_iff (by simp)).mpr k
    refine ⟨?_,fun z y => l (.inr ⟨z.le,y⟩)⟩
    have n : 5<(cartEquations S).height := lt_of_le_of_ne v fun g =>
      l (.inr ⟨by rw [←g];norm_num,(fifth_necessary s p g.symm u).2.2⟩)
    exact (ENat.add_one_le_iff (by simp)).mpr n
  intro b
  refine lt_of_le_of_ne e.level ?_
  intro y
  have k := (e.high s p u b).1
  rw [y,(m.shell_real h 0).2.2.2.2] at k
  norm_num at k

theorem active_seven (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=7) (a : ¬rotations m S) :
    ∃! T, parent m h S T := by
  obtain ⟨T,e,_⟩ := envelope s p u
  obtain ⟨b,v⟩ := e.high s p u (above k.ge)
  have z : equationsOf T<equationsOf S := by
    apply lt_of_le_not_ge (antitone e.sub)
    intro y
    apply a
    have q := le_antisymm (antitone e.sub) y
    intro ω D w
    rw [←q]
    exact e.stable ω D w
  have y := (same_prime s).mp p
  have g := (same_prime e.level).mp e.prime
  have t : (cartEquations T).height=6 := by
    apply le_antisymm _ b
    rw [cartesian_count (S:=T) (m:=m) (fun _ i => (e.level i).1)]
    rw [cartesian_count (S:=S) (m:=m) (fun _ i => (s i).1)] at k
    exact rank_step y g z (n:=6) (by norm_num;exact k.le)
  have j : parent m h S T := ⟨e.sub,e.level,e.closed,e.persists,e.prime,t,v t⟩
  have d : (cartEquations S).height=6+1 := by rw [k];norm_num
  exact parent.unique (j.enlarge d) e.universal (by simp) d

theorem ordinary {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
    (c : m.CartesianMotion I p v) (j : s∈I) (l : m.angular (p s) (v s)=0) :
    ∃! T, Envelope m (m.energy (p s) (v s)) (Trace.hull m (p s,v s)) T ∧
      (T=m.shell (m.energy (p s) (v s)) 0 ↔
        (cartEquations (Trace.arc I p v)).height=6) := by
  have a : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨Trace.valid c _ (Trace.holds j),rfl,l⟩
  obtain ⟨T,e,u⟩ := envelope (Trace.level a) (Trace.cart_prime a) (Trace.persistent m _)
  refine ⟨T,⟨e,?_⟩,fun _ y => u _ y.1⟩
  rw [(Trace.same_equations c j).1]
  have g := one_relation (Trace.in_plane a)
  refine ⟨fun y => ?_,fun t => e.whole_of_direction (Trace.level a)
    (Trace.cart_prime a) (Trace.persistent m _) t.le g⟩
  rcases Trace.hull_zero a with t|t
  · exact t
  have z := (e.high (Trace.level a) (Trace.cart_prime a) (Trace.persistent m _)
    (above (le_trans (by norm_num : (7:ℕ∞)≤8) t))).1
  rw [y,(m.shell_real _ _).2.2.2.2] at z
  norm_num at z

end
end Three.RealPhase.Data.Family
