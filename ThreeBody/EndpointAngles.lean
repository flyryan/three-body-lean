module

public import ThreeBody.MovingTime

/-! # Continuous dependence of normalized histories on the prescribed boundary point -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {Q : ℕ → Path E} {T t s : ℝ} {e u : E} {τ r : ℕ → ℝ}

abbrev Directions := {j : DiskPoint // j.1^2+j.2^2 = 1}
abbrev Cylinder := Directions × unit

def contact (j : Directions) : DiskPoint := (j.val.1^2, j.val.1*j.val.2)

lemma contact_equator (j : Directions) : Equator (contact j) := by
  have hj := j.property
  simp only [Equator,radius2,contact]
  linear_combination j.val.1^2 * hj

lemma contact_surjective {z : DiskPoint} (hz : Equator z) :
    ∃ j : Directions, contact j = z := by
  obtain ⟨a,b,he,ha,hb⟩ := equator_lift hz
  exact ⟨⟨(a,b),he⟩,Prod.ext ha hb⟩

lemma directions_compact : CompactSpace Directions := by
  refine (isCompact_iff_compactSpace (s := {j : DiskPoint | j.1^2+j.2^2 = 1})).mp ?_
  apply (isCompact_Icc (a := ((-1:ℝ),(-1:ℝ))) (b := ((1:ℝ),(1:ℝ)))).of_isClosed_subset
  · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  intro z hz
  change z.1^2 + z.2^2 = 1 at hz
  have hu {a b : ℝ} (h : a^2+b^2 = 1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith only [h,sq_nonneg b,sq_nonneg (a+1),sq_nonneg (a-1)]
  have hx := hu hz
  have hy := hu ((add_comm _ _).trans hz)
  exact ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩

lemma unit_track [ProperSpace E] (H : BasisPair e u) {a b : ℝ} (h : 0 < a^2+b^2) :
    ∃ T P, Track 0 T P ∧ P.x 1 = a • e ∧ P.y 1 = b • e := by
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose τ Q F hx hy using fun n => exact_open (H.perturb h (hd n))
  have hx' : Tendsto (fun n => (Q n).x 1) atTop (𝓝 (a • e)) := by
    have hh := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := a • e)
    simpa only [hx,mul_zero,zero_smul,add_zero] using
      hh.add ((hd'.const_mul (-b)).smul_const u)
  have hy' : Tendsto (fun n => (Q n).y 1) atTop (𝓝 (b • e)) := by
    have hh := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := b • e)
    simpa only [hy,mul_zero,zero_smul,add_zero] using
      hh.add ((hd'.const_mul a).smul_const u)
  have hp : 0 < ‖a • e‖^2+‖b • e‖^2 := by
    simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.first,one_pow,mul_one] using h
  obtain ⟨T,P,G,he,hf,φ,_,_,C⟩ := cluster F (fun _ => le_rfl) tendsto_const_nhds hx' hy' hp
  have hu := no_flat_limit (fun n => F (φ n)) G C
  exact ⟨T,P,G.track hu,he,hf⟩

structure Directed (e : E) (j : Directions) (T : ℝ) (P : Path E) : Prop where
  track : Track 0 T P
  x : P.x 1 = j.val.1 • e
  y : P.y 1 = j.val.2 • e

variable {j : Directions}
namespace Directed
variable (H : Directed e j T P)
include H

lemma size (he : ‖e‖ = 1) : P.I 1 = 1 := by
  simp only [Path.I,H.x,H.y,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  exact j.property

lemma history : History E (view T P) := by
  have ht := H.track
  refine ⟨T,P.physical T,⟨ht.limitArc.motion,ht.physical_free,?_⟩,rfl⟩
  simp only [Path.detGram,Path.x_end P ht.time,Path.y_end P ht.time,H.x,H.y,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

lemma terminal (he : ‖e‖ = 1) : view T P 1 = contact j := by
  rw [view_at H.track.time (right_mem_Ioc.mpr zero_lt_one)]
  simp only [Path.shape,H.size he,H.x,H.y,div_one,contact,norm_smul,Real.norm_eq_abs,
    he,mul_one,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    one_pow]
  rw [mul_comm]

end Directed

lemma endpoint_convergence [ProperSpace E] (he : ‖e‖ = 1)
    {js : ℕ → Directions} (hj : Tendsto js atTop (𝓝 j))
    (H : ∀ n, Directed e (js n) (τ n) (Q n)) (G : Directed e j T P)
    (hr : ∀ n, r n ∈ unit) (hl : Tendsto r atTop (𝓝 t)) (ht : t ∈ unit) :
    Tendsto (fun n => view (τ n) (Q n) (r n)) atTop (𝓝 (view T P t)) := by
  have hj' := (continuous_subtype_val.tendsto j).comp hj
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hx : Tendsto (fun n => (Q (ns n)).x 1) atTop (𝓝 (j.val.1 • e)) :=
    ((hj'.fst_nhds.smul_const e).comp hns).congr'
      (Eventually.of_forall fun n => (H (ns n)).x.symm)
  have hy : Tendsto (fun n => (Q (ns n)).y 1) atTop (𝓝 (j.val.2 • e)) :=
    ((hj'.snd_nhds.smul_const e).comp hns).congr'
      (Eventually.of_forall fun n => (H (ns n)).y.symm)
  have hp : 0 < ‖j.val.1 • e‖^2+‖j.val.2 • e‖^2 := by
    simp only [norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,j.property,one_pos]
  obtain ⟨L,W,A,ha,hb,φ,hφ,_,C⟩ := cluster (fun n => (H (ns n)).track)
    (fun _ => le_rfl) tendsto_const_nhds hx hy hp
  have F (n : ℕ) := (H (ns (φ n))).track
  have R : Directed e j L W := ⟨A.track (no_flat_limit F A C),ha,hb⟩
  have eq := G.history.same_end R.history ((G.terminal he).trans (R.terminal he).symm)
  refine ⟨φ,?_⟩
  rw [eq]
  exact moving_view F R.track C (fun n => (H (ns (φ n))).size he)
    (fun n => hr (ns (φ n))) ((hl.comp hns).comp hφ.tendsto_atTop) ht

theorem continuous_family [ProperSpace E] (B : BasisPair e u) :
    ∃ f : Directions → ℝ → DiskPoint, Continuous (fun z : Cylinder => f z.1 z.2.val) ∧
      ∀ j, History E (f j) ∧ f j 1 = contact j := by
  choose τ Q H hx hy using fun j : Directions => unit_track B
    (show 0 < j.val.1^2+j.val.2^2 by rw [j.property]; exact one_pos)
  have F (j : Directions) : Directed e j (τ j) (Q j) := ⟨H j,hx j,hy j⟩
  refine ⟨fun j => view (τ j) (Q j),continuous_iff_seqContinuous.mpr ?_,
    fun j => ⟨(F j).history,(F j).terminal B.first⟩⟩
  intro z a hz
  exact endpoint_convergence B.first hz.fst_nhds (fun n => F (z n).1) (F a.1)
    (fun n => (z n).2.property) ((continuous_subtype_val.tendsto a.2).comp hz.snd_nhds) a.2.property

end Shapes

end ThreeBody
