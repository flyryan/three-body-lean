module

public import ThreeBody.ReleaseCompact
public import ThreeBody.RegularExit

/-! # A bounded set of all noncollinear continuations of a release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {z : ℝ → State E}

def phase (q v : ℝ → Bodies E) := fun t => (q t,v t)
def area (z : State E) := ‖leftGap z.1‖^2 * ‖rightGap z.1‖^2 - ⟪leftGap z.1,rightGap z.1⟫^2
def regular (z : State E) := Sundman.ordinary z.1

lemma area_cont : Continuous (area (E := E)) := by unfold area leftGap rightGap;fun_prop

omit [InnerProductSpace ℝ E] in
lemma regular_near {p : State E} (hp : regular p) : ∀ᶠ w in 𝓝 p, regular w := by
  have h : ContinuousAt (fun z : State E => z.1) p := continuousAt_fst
  have a := h.snd.fst.sub h.fst
  have b := h.snd.snd.sub h.snd.fst
  unfold regular Sundman.ordinary Gaps.regular at hp
  filter_upwards [a.norm.eventually (lt_mem_nhds hp.1),b.norm.eventually (lt_mem_nhds hp.2.1),
    (a.add b).norm.eventually (lt_mem_nhds hp.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

lemma Drop.own (H : Drop M r q v) : Extension (field M) area r (phase q v) r (phase q v) :=
  ⟨le_rfl,fun _ _ => rfl,H.rank,fun u hu => (H.speed u hu).prodMk (H.newton u hu)⟩

lemma Drop.extend (H : Drop M r q v) (G : Extension (field M) area r (phase q v) T z) :
    Drop M T (fun s => (z s).1) (fun s => (z s).2) := by
  have he := G.agrees (left_mem_Icc.mpr H.time.le)
  exact ⟨H.time.trans_le G.length,(congrArg Prod.snd he).trans H.rest,G.positive,
    fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd⟩

def Strong (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 ≤ imbalance M Q V ∧ impulse M Q V < 0

lemma Strong.committed {Q V : Bodies E} (h : Strong M Q V) : Committed M Q V :=
  ⟨h.1,h.2.1,h.2.2.le⟩

def radiusAt (M : Masses) (r : ℝ) (Q V : Bodies E) :=
  let k := vmax M (clearance M (impulse M Q V))
  max (‖Q‖ + k*((r-(A M Q V)⁻¹)-r)) k

theorem Drop.bound_end (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Ioc 0 T)
    (hc : Strong M (q r) (v r)) :
    T ≤ r-(A M (q r) (v r))⁻¹ ∧
    (q T,v T) ∈ safeSet E (clearance M (impulse M (q r) (v r))) (radiusAt M r (q r) (v r)) := by
  have hd := H.deadline hr
  have hδ := clearance_pos M hc.2.2.ne
  have hs {t : ℝ} (ht : t ∈ Icc r T) := H.separation hg (Ioc_subset_Icc_self hr) hc.committed ht
  let k := vmax M (clearance M (impulse M (q r) (v r)))
  have hv (s : ℝ) (hu : s ∈ Icc r T) : ‖v s‖ ≤ k := by
    obtain ⟨hl,ha,hb⟩ := hs hu
    exact H.velocity_bound ⟨hr.1.le.trans hu.1,hu.2⟩ hδ hl ha hb
  have hm := H.travel (Ioc_subset_Icc_self hr) hv
  obtain ⟨hl,ha,hb⟩ := hs (right_mem_Icc.mpr hr.2)
  have hy : ‖x (q T)‖ ≤ ‖(q T).2.1-(q T).1‖ := le_of_sq_le_sq ha.le (norm_nonneg _)
  have hz : ‖x (q T)‖ ≤ ‖(q T).2.2-(q T).1‖ := le_of_sq_le_sq (ha.trans hb).le (norm_nonneg _)
  refine ⟨hd.le,?_,hl.trans hy,hl,hl.trans hz⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  apply max_le_max _ (hv T (right_mem_Icc.mpr hr.2))
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hd.le r) (show 0 ≤ k from sqrt_nonneg _)
  change ‖q T‖ ≤ ‖q r‖ + k * _
  linarith only [hh,hm,norm_le_norm_sub_add (q T) (q r)]

theorem Drop.window (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Extension (field M) area r (phase q v) T z) :
    T ≤ r-(A M (q r) (v r))⁻¹ ∧
    z T ∈ safeSet E (clearance M (impulse M (q r) (v r))) (radiusAt M r (q r) (v r)) := by
  have hh := H.extend G
  have h₀ : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z r = (q r,v r) := G.agrees (right_mem_Icc.mpr H.time.le)
  have hb := hh.bound_end (by rw [h₀];exact hg) (r := r) ⟨H.time,G.length⟩
    (by rw [h₁];exact hc)
  rw [h₁] at hb
  exact hb

end ThreeBody.Release
