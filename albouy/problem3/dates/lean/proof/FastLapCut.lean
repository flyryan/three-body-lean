import FastLapShort

/-! The shift of the comparison dates does not change under restriction to an invariant plane. -/
namespace Three.FastLap
noncomputable section
open Filter Topology Set PoleClock PoleEllipse PoleChart FastTurn


open PoleFlat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : PoleClock.Field E} {P : E →L[ℝ] E} {x : E}

theorem under (u : Cut A P) (d : Lap A.O A.K (P x)) (k : ∀ t, P (d.point t) = d.point t) :
    ∃ l : Lap u.field.O u.field.K x, l.date = d.date ∧ l.period = d.period := by
  let y := fun t => d.point t + (x - P x)
  have eq (t) : P (y t) = d.point t := by
    simp [y,k t,u.idem]
  let c : Cycle (P ⁻¹' A.O) (A.K ∘ P) x := {
    point := y
    date := d.date
    period := d.period
    start := by unfold y; rw [d.start]; abel
    finish := by unfold y; rw [d.finish]; abel
    gain := d.gain
    inside := by
      intro t
      change P (y t) ∈ A.O
      rw [eq]
      exact d.inside _
    path := fun t b => (d.path _ b).add analyticAt_const
    time := d.time
    run := by
      intro t
      rw [Function.comp_apply,eq]
      exact (d.run t).add_const _
  }
  exact ⟨⟨c,d.len,d.bounds⟩,rfl,rfl⟩

theorem planar {p : Site} {z : State} {l : V ℝ} {c ε : ℝ}
    (a : PlaneGap.compatible l p.L) (j : c ≠ 0) (k : 0 < ε)
    (h : shift l z ∈ (tight p c ε).O) :
    ∃ r : Lap (PoleFlat.cut (p:=p) a).field.O (PoleFlat.cut (p:=p) a).field.K z,
      |r.shift c r.period| < ε := by
  obtain ⟨d,i,s⟩ := patch j k h
  have fix (y) : shift l (d.point y) = d.point y := by
    apply fixed
    apply plane_of_spin
    · rw [(s y).angle]
      exact h.1
    · rw [(s y).angle]
      exact (image a.1 z).parallel
  obtain ⟨r,g,e⟩ := under (x:=z) (PoleFlat.cut (p:=p) a) d fix
  exact ⟨r,by rw [Lap.shift,g,e]; exact i⟩

end
end Three.FastLap
