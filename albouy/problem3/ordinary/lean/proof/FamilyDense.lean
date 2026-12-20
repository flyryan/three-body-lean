import FamilyHigh

/-! Exactly when forgetting the spatial orientation recovers the
whole joint level. This is algebraic density, with no assertion
of metric recurrence or of an orbit visiting every orientation. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S T : Set Snapshot}
  (e : Envelope m h S T) (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime) (u : m.Persists S)

lemma Step.mono {ℓ : V ℝ} {n} (x : Step m h ℓ S T n) :
    (cartEquations T).height≤(cartEquations S).height :=
  Ideal.height_mono (show cartEquations T≤cartEquations S from
    fun _ k _ j => k _ (x.sub j))

include e

lemma Envelope.whole_of_four (d : (cartEquations S).height≤4) : T=m.shell h 0 := by
  rcases e.level.eq_or_ssubset with i|i
  · exact i
  have k := (extra_five i.1 (extra_of_closed i e.closed)).trans (e.toStep.mono.trans d)
  norm_num at k

include s p u
lemma Envelope.whole_of_direction (t : (cartEquations S).height≤6) (b : planeRelation S) :
    T=m.shell h 0 := by
  have w := e.free (six_triangle s p t u)
  rcases e.level.eq_or_ssubset with i|i
  · exact i
  have a := extra_five i.1 (extra_of_closed i e.closed)
  have q := (same_prime e.level).mp e.prime
  have g := (same_prime s).mp p
  have l : equationsOf T<equationsOf S := by
    refine lt_of_le_not_ge (antitone e.sub) ?_
    intro v
    apply w
    apply Pos.transfer _ b
    rw [Tilt.proj_eq (m:=m) (S:=T) (fun _ k => (e.level k).1),
      Tilt.proj_eq (m:=m) (S:=S) (fun _ k => (s k).1)]
    exact Ideal.comap_mono v
  have y : (cartEquations T).height≤5 := by
    rw [cartesian_count (m:=m) (S:=S) (fun _ k => (s k).1)] at t
    rw [cartesian_count (m:=m) (S:=T) (fun _ k => (e.level k).1)]
    exact rank_step g q l (n:=5) (by norm_num;exact t)
  exact (w (fifth_necessary e.level e.prime (le_antisymm y a) e.persists).2.2).elim

theorem Envelope.whole_iff :
    T=m.shell h 0 ↔ (cartEquations S).height=4 ∨
      ((cartEquations S).height≤6 ∧ planeRelation S) := by
  refine ⟨?_,fun o => o.elim (fun z => e.whole_of_four z.le)
    (fun z => e.whole_of_direction s p u z.1 z.2)⟩
  intro t
  have nh : ¬Family.high S := by
    intro g
    have b := (e.high s p u g).1
    rw [t,(m.shell_real h 0).2.2.2.2] at b
    norm_num at b
  have y : (cartEquations S).height≤6 :=
    (ENat.lt_add_one_iff (by simp)).mp (show (cartEquations S).height<6+1 from
      lt_of_not_ge (fun z => nh (above z)))
  rcases Freedom.triple (d:=4) (Freedom.four_le s) (by norm_num;exact y)
      (by simp) with z|z|z
  · exact .inl z
  · exact .inr ⟨y,(fifth_necessary s p z u).2.2⟩
  exact .inr ⟨y,Classical.byContradiction fun b => nh ⟨z.ge,fun _ => b⟩⟩

end
end Three.RealPhase.Data.Family
