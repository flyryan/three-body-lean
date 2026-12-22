module

public import ThreeBody.SpatialCubic

/-! # The exact mass-dependent two-thirds law at all three types of binary collision -/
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

lemma inverse_punctured (t : ℝ) :
    Tendsto (inverse M e z) (𝓝[≠] (clock M e z t)) (𝓝[≠] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hh := H.inverse_cont (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩)
  rw [ContinuousAt,H.back] at hh
  refine ⟨hh.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (H.live_open.mem_nhds (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩))] with u hu h
  exact fun he => hu ((H.forth h).symm.trans (congrArg (clock M e z) he))

lemma read_limit {A : Type*} [TopologicalSpace A] {f g : ℝ → A} {v : A}
    (hh : Tendsto f (𝓝[≠] t) (𝓝 v)) (he : ∀ s, g (clock M e z s) = f s) :
    Tendsto g (𝓝[≠] (clock M e z t)) (𝓝 v) := by
  apply (hh.comp (H.inverse_punctured t)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (H.live_open.mem_nhds (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩))] with u hu
  rw [Function.comp_apply,←he,H.forth hu]

lemma point (t : ℝ) : orbit M e z (clock M e z t) = pos M (z t) := by
  rw [inside (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩),(H.sync t).1]

lemma factor (t : ℝ) : ContinuousAt (fun u => β M e (z u)) t :=
  (β_smooth M e (H.full t).1).continuousAt.comp H.full.cont.continuousAt

theorem collision₁ (hz : r₁ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).2.1 - (orbit M e z u).1‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₁+M.m₂)/2))) := by
  obtain ⟨hr,ha,hb,_⟩ := (H.valid t).binary₁ (H.full t).1 hz
  let g (s : ℝ) := β M e (z s) * (r₂ (z s) * r₃ (z s))
  have hd : HasDerivAt (fun s => (z s).1.1) (β M e (z t) • X₁ M (z t)) t :=
    (H.full t).2.fst.fst
  have hg : ContinuousAt g t := (H.factor t).mul
    (((r₂_continuous.comp H.full.cont).mul (r₃_continuous.comp H.full.cont)).continuousAt)
  have hp : 0 < g t := mul_pos (β_pos _ _ _) (mul_pos ha hb)
  have hX : ‖β M e (z t) • X₁ M (z t)‖^2 = (g t)^2 * (M.G*(M.m₁+M.m₂)/2) := by
    rw [norm_smul,Real.norm_of_nonneg (β_pos _ _ _).le,mul_pow,(H.valid t).X₁_sq (H.full t).1 hz]
    unfold g
    ring
  have hτ (s : ℝ) : HasDerivAt (clock M e z) (g s * ‖(z s).1.1‖^2) s := by
    convert! H.clock_deriv s using 1
    unfold g tick vol r₁ r₂ r₃
    ring
  have hh := cubic_law hd hr hg hp hX
    (half_pos (mul_pos M.grav (add_pos M.h₁ M.h₂))) hτ
  apply H.read_limit hh
  intro s
  have he := (H.valid s).edges.1
  unfold leftGap at he
  rw [H.point,he,Q_norm]

theorem collision₂ (hz : r₂ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).2.2 - (orbit M e z u).2.1‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₂+M.m₃)/2))) := by
  have h := H.cyclic.collision₁ hz
  simp only [H.orbit_reindex,clock_reindex] at h
  exact h

theorem collision₃ (hz : r₃ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).1 - (orbit M e z u).2.2‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₃+M.m₁)/2))) := by
  have h := H.cyclic.collision₂ hz
  simp only [H.orbit_reindex,clock_reindex] at h
  exact h

end Run

end ThreeBody.Space
