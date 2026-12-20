import RadialSides

/-! For a preserved prime family with an extra Gram equation, four
measurements at zero angular momentum or six at nonzero momentum
already have a polynomial relation. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry Restriction
attribute [local instance] edgeCount

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S T : Set Snapshot}

lemma single_mem (e i) : single e i∈Shape.ring := by
  cases i
  · exact rate_mem _
  exact side_mem _

lemma all_mem (i) : all i∈Shape.ring := by
  rcases i with _|(_|(_|e))
  · exact rate_mem .z
  · exact rate_mem .y
  · exact rate_mem .x
  exact side_mem e

lemma single_ordinary (e) : Ordinary (single e) := side_ordinary.more (rate_ordinary e)

lemma all_ordinary : Ordinary all :=
  ((single_ordinary .x).more (rate_ordinary .y)).more (rate_ordinary .z)

lemma weaken {ι : Type} {v : ι → Phase} (g : S ⊆ T) (a : Clear (equationsOf S) v) :
    Clear (equationsOf T) v :=
  fun _ k => a _ (Family.antitone g k)

theorem prime_zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Shape.extra m h 0 S) (e) : ¬Clear (equationsOf S) (single e) := by
  intro z
  obtain ⟨T,w,_⟩ := Family.envelope s p u
  have b := weaken w.sub z
  obtain ⟨_,r⟩ := frame w.level (sub b)
  have k := (w.high s p u ((Shape.zero s p u).mp a)).1
  rw [cartesian_count (m:=m) (fun _ i => (w.level i).1)] at k
  refine three r ((same_prime w.level).mp w.prime) ?_ k (single_mem e)
    (single_ordinary e) (by rw [Fintype.card_option,card]) b
  intro ω
  obtain ⟨D,g⟩ := m.spin ω
  exact Shape.action g (w.stable _ _ g)

theorem prime_nonzero (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Shape.extra m h ℓ S) : ¬Clear (equationsOf S) all := by
  intro z
  obtain ⟨D,g⟩ := m.spin ℓ
  obtain ⟨T,w,x⟩ := Family.step g s (cross_self _) p u
  have b := weaken w.sub z
  obtain ⟨_,r⟩ := frame w.level (sub (sub (sub b)))
  have j : T ⊂ m.shell h ℓ := by
    refine lt_of_le_of_ne w.level ?_
    intro y
    have t := ((Shape.nonzero s l p u).mp a).trans w.bound
    rw [y,(m.shell_real h ℓ).2.2.2.2] at t
    norm_num at t
  have k := proper_six w.level l w.persists (extra_of_closed j w.closed)
  rw [cartesian_count (m:=m) (fun _ i => (w.level i).1)] at k
  have v : Maintains D (equationsOf T) := by rw [x];exact core_stable _ _
  exact five r ((same_prime w.level).mp w.prime) l (Shape.action g v) k
    all_mem all_ordinary (by simp [card]) b

#print axioms prime_zero
#print axioms prime_nonzero
end
end Three.RealPhase.Data.Radial
