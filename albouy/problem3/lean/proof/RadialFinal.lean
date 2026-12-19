import RadialExceptional

/-! The finite list is uniform in the three squared distances.
It holds on the full invariant hull of any ordinary arc. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction Trace

variable {m : Data} {S : Set Snapshot} {h : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

theorem finite (k : S ⊆ m.shell h 0) (u : m.Persists S) (d : ¬Shape.lengths S)
    (b : Shape.extra m h 0 S) : sideFinite S :=
  exceptional k d (fun e => (zero k u e).mpr b)

theorem free_sides (k : S ⊆ m.shell h 0) (g : (cartEquations S).IsPrime)
    (u : m.Persists S) (d : ¬Shape.lengths S) (e) :
    Relation (four e) S ↔ algebraicRates S :=
  (zero k u e).trans (Shape.free_lengths k g u d)

theorem ordinary (c : m.CartesianMotion I p v) (j : s∈I)
    (l : m.angular (p s) (v s)=0) (d : ¬Shape.lengths (Trace.arc I p v)) :
    let T := Trace.hull m (p s,v s)
    let k := (cartEquations T).height
    let a := (positionEquations T).height
    (k=6 ∧ a=2 ∧ ∀ e, ¬Relation (four e) T) ∨
      (((k=8 ∧ a=2) ∨ (k=9 ∧ a=3)) ∧ (∀ e, Relation (four e) T) ∧ sideFinite T) := by
  dsimp only
  have t : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨Trace.valid c _ (holds j),rfl,l⟩
  have u : ¬Shape.lengths (hull m (p s,v s)) := by
    rintro ⟨f,n,z⟩
    exact d ⟨f,n,fun _ k => z _ (contains_arc c j k)⟩
  have z := Shape.counts_free c j l d
  dsimp only at z
  obtain ⟨hk,hd⟩ := same_equations c j
  rw [hk,hd] at z
  have w (e) := (zero (Trace.level t) (persistent m _) e).trans (Shape.zero_seed t)
  rcases z with ⟨b,y⟩|⟨b,_⟩
  · refine Or.inl ⟨b,y,fun e g => ?_⟩
    have q := (w e).mp g
    rw [b] at q
    norm_num at q
  have r : 8≤(cartEquations (hull m (p s,v s))).height := by
    rcases b with ⟨g,_⟩|⟨g,_⟩
    · exact g.ge
    exact (by norm_num : (8:ℕ∞)≤9).trans g.ge
  have a := fun e => (w e).mpr r
  exact Or.inr ⟨b,a,exceptional (Trace.level t) u a⟩

#print axioms finite
#print axioms ordinary
end
end Three.RealPhase.Data.Radial
