/-- The momentum correction is a sum over the three directed edges. -/
lemma field_reindex (M : Masses) (e : ℝ) (p : Phase) :
    field (Relabel.next M) e (reindex p) = reindex (field M e p) := by
  have shift : delta (Relabel.next M) e (reindex p) = delta M e p := by
    unfold delta
    rw [R_reindex,add_comm _ (db _ _ (X₃ _ _) _),← add_assoc]
    rfl
  unfold field
  rw [shift]
  rfl

lemma β_reindex (M : Masses) (e : ℝ) (p : Phase) :
    β (Relabel.next M) e (reindex p) = β M e p := by
  have hs (q : Phase) : sizeSq (reindex q) = sizeSq q := by
    rw [sizeSq,sizeSq,R_reindex]
    ring!
  have hr (q : Phase) : rateR (reindex p) (reindex q) = rateR p q := by
    unfold rateR
    ring!
  simp only [β,weight,leak,field_reindex,hs,hr,R_reindex,vol_reindex]

lemma Run.cyclic (H : Run M e z) :
    Run (Relabel.next M) e (fun s => reindex (z s)) := by
  refine ⟨fun s => ⟨?_,?_⟩, fun s => (H.valid s).cyclic⟩
  · rw [R_reindex]
    exact (H.full s).1
  have d := (H.full s).2
  rw [flow,β_reindex,field_reindex]
  exact (d.fst.snd.fst.prodMk (d.fst.snd.snd.prodMk d.fst.fst)).prodMk
    (d.snd.snd.fst.prodMk (d.snd.snd.snd.prodMk d.snd.fst))
