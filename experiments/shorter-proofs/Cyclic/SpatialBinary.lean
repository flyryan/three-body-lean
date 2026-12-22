module

public import ThreeBody.SpatialSpectator

/-! # Two-sided directions and the motion of the third body in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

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



namespace Run
variable (H : Run M e z)
include H

theorem direction₁ (hz : r₁ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).2.1 - (orbit M e z u).1))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.1)) := by
  apply H.read_limit (H.ray₁_limit hz)
  intro s
  rw [H.point]

theorem spectator₁ (hz : r₁ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).2.2) (vel M (z t)).2.2 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).2.2) (M.accel (pos M (z t))).2.2 (clock M e z t) := by
  obtain ⟨_,ha,hb,_⟩ := (H.valid t).binary₁ (H.full t).1 hz
  apply H.spectator (i := fun q => q.2.2) (fun _ _ _ h => h.snd.snd)
    (by fun_prop) (vel₃_continuous M ha hb)
  obtain ⟨n₁,n₂,n₃⟩ := gap_norms (H.valid t)
  have h₁ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₂]; exact ha)
  have h₂ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₃]; exact hb)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  simp only [Masses.accel]
  fun_prop

theorem direction₂ (hz : r₂ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).2.2 - (orbit M e z u).2.1))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.2.1)) := by
  apply H.read_limit (H.ray₂_limit hz)
  intro s
  rw [H.point]

theorem spectator₂ (hz : r₂ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).1) (vel M (z t)).1 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).1) (M.accel (pos M (z t))).1 (clock M e z t) := by
  have h := H.cyclic.spectator₁ hz
  simp only [H.orbit_reindex,speed_reindex,clock_reindex,(H.valid t).position_reindex,
    ← Relabel.cycle_accel] at h
  exact h

theorem direction₃ (hz : r₃ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).1 - (orbit M e z u).2.2))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.2.2)) := by
  apply H.read_limit (H.ray₃_limit hz)
  intro s
  rw [H.point]

theorem spectator₃ (hz : r₃ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).2.1) (vel M (z t)).2.1 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).2.1) (M.accel (pos M (z t))).2.1 (clock M e z t) := by
  have h := H.cyclic.spectator₂ hz
  simp only [H.orbit_reindex,speed_reindex,clock_reindex,(H.valid t).position_reindex,
    ← Relabel.cycle_accel] at h
  exact h

end Run

end ThreeBody.Space
