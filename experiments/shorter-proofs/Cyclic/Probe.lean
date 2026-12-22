module

public import ThreeBody.SpaceRay
public import ThreeBody.SpatialContact

/-! # Cyclic changes of the ordered bodies in the spatial lift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
variable {M : Masses} {e : ℝ} {p q : Phase}

/-- The oriented edges 12, 23, 31 and their momenta follow the same cycle. -/
def reindex (p : Phase) : Phase := (Relabel.cycle p.1, Relabel.cycle p.2)

lemma R_reindex (p : Phase) : R (reindex p) = R p := by
  unfold R
  ring!

lemma vol_reindex (p : Phase) : vol (reindex p) = vol p := by
  unfold vol
  ring!

lemma K_reindex (M : Masses) (e : ℝ) (p : Phase) :
    K (Relabel.next M) e (reindex p) = K M e p := by
  simp only [K,vol_reindex]
  ring!

lemma Valid.cyclic (H : Valid M e p) : Valid (Relabel.next M) e (reindex p) := by
  refine ⟨(K_reindex M e p).trans H.energy, ?_, congrArg Relabel.cycle H.horizontal, ?_⟩
  · change Q p.1.2.1 + Q p.1.2.2 + Q p.1.1 = 0
    rw [add_comm _ (Q p.1.1), ← add_assoc]
    exact H.closed
  · change b₂ p + b₃ p + b₁ p = 0
    rw [add_comm _ (b₁ p), ← add_assoc]
    exact H.balanced

lemma centered_reindex (M : Masses) (X : Bodies E) :
    centered (Relabel.next M) (Relabel.cycle X) = Relabel.cycle (centered M X) := by
  have he : (Relabel.next M).center (Relabel.cycle X) = M.center X := by
    simp only [Masses.center, Masses.total, Relabel.next, Relabel.cycle]
    congr 1 <;> ac_rfl
  unfold centered
  rw [he]
  rfl

lemma Valid.position_reindex (H : Valid M e p) :
    pos (Relabel.next M) (reindex p) = Relabel.cycle (pos M p) := by
  have h := centered_reindex M (pos M p)
  rw [centered_id H.center] at h
  change centered (Relabel.next M) (0,Q p.1.2.1,-Q p.1.1) = _
  rw [← H.edges.2.1, ← H.edges.1]
  exact (anchor _ (Relabel.cycle (pos M p))).trans h

lemma Valid.same_reindex (H : Valid M e p) (I : Valid M e q) (h : pos M p = pos M q) :
    pos (Relabel.next M) (reindex p) = pos (Relabel.next M) (reindex q) := by
  rw [H.position_reindex,I.position_reindex,h]

variable {z : ℝ → Phase}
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

end ThreeBody.Space
