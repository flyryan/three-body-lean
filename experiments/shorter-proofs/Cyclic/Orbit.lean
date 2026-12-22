/-- Changing the first label preserves the clock and the physical time interval. -/
lemma clock_reindex (M : Masses) (e : ℝ) (z : ℝ → Phase) :
    clock (Relabel.next M) e (fun s => reindex (z s)) = clock M e z := by
  funext t
  simp only [clock,tick,β_reindex,vol_reindex]

lemma Run.orbit_reindex (H : Run M e z) (u : ℝ) :
    orbit (Relabel.next M) e (fun s => reindex (z s)) u = Relabel.cycle (orbit M e z u) := by
  have h : lifetime (Relabel.next M) e (fun s => reindex (z s)) = lifetime M e z :=
    congrArg Set.range (clock_reindex M e z)
  by_cases hu : u ∈ lifetime M e z
  · rw [inside (h.symm ▸ hu),inside hu,place,place,inverse,inverse,clock_reindex]
    exact (H.valid _).position_reindex
  rw [orbit, ite_eq_right (by rwa [h]), orbit, ite_eq_right hu]
  rfl

lemma speed_reindex (M : Masses) (e : ℝ) (z : ℝ → Phase) (u : ℝ) :
    speed (Relabel.next M) e (fun s => reindex (z s)) u = Relabel.cycle (speed M e z u) := by
  simp only [speed,inverse,clock_reindex]
  rfl
