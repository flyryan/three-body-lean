module

public import ThreeBody.Field
public import ThreeBody.Similarity

/-! # An interior meeting determines the entire arc on both sides -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {P Q : Path E} {T S : ℝ}

lemma end_tendsto {F : Type*} [TopologicalSpace F] {a b : ℝ} {f : ℝ → F}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
  (hc b (right_mem_Icc.mpr hab.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self))

lemma end_eq {F : Type*} [TopologicalSpace F] [T2Space F] {a b : ℝ} {f g : ℝ → F}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ContinuousOn g (Icc a b))
    (he : EqOn f g (Ioo a b)) : f b = g b := by
  apply tendsto_nhds_unique (end_tendsto hab hc)
  apply (end_tendsto hab hd).congr'
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact (he ht).symm

namespace Motion
variable (H : Motion D T P)
include H

lemma det_cont : ContinuousOn P.detGram (Icc 0 T) :=
  ((H.xc.norm.pow 2).mul (H.yc.norm.pow 2)).sub ((H.xc.inner H.yc).pow 2)

lemma inertia_strict [Nonempty ι] : StrictMonoOn P.I (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) H.inertia_cont
  rw [interior_Icc]
  intro t ht
  rw [(H.inertia_deriv ht).deriv]
  exact mul_pos (by norm_num) (H.radial_pos ht)

lemma end_positive [Nonempty ι] : 0 < P.I T := by
  rw [← H.inertia_zero]
  exact H.inertia_strict (left_mem_Icc.mpr H.time.le) (right_mem_Icc.mpr H.time.le) H.time

variable [Nonempty ι] (G : Motion D T Q) (U : Unaligned P T) (Z : Unaligned Q T)
include G U Z

/-- Matching positions at an interior time forces velocity matching there. -/
lemma pin {u : ℝ} (hu : u ∈ Ioo 0 T) (hx : Q.x u = P.x u) (hy : Q.y u = P.y u) :
    Q.state u = P.state u := by
  obtain ⟨J,V⟩ := H.virial U
  have hj := H.jet V U hu
  have hv := H.rep V U hu
  obtain ⟨_,hl⟩ := (H.restrict hu.1 hu.2.le).common_clock (G.restrict hu.1 hu.2.le)
    (U.restrict hu.2.le) (Z.restrict hu.2.le) one_pos (by simpa using hx) (by simpa using hy)
  have cx := (G.dx u hu).continuousAt
  have cy := (G.dy u hu).continuousAt
  have cv : ContinuousAt (fun s => (P.tensor s).X (Q.x s) (Q.y s)) u :=
    (hj.da.continuousAt.smul cx).add (hj.db.continuousAt.smul cy)
  have cw : ContinuousAt (fun s => (P.tensor s).Y (Q.x s) (Q.y s)) u :=
    (hj.db.continuousAt.smul cx).add (hj.dc.continuousAt.smul cy)
  have h1 : Q.v u = (P.tensor u).X (Q.x u) (Q.y u) := by
    apply tendsto_nhds_unique ((G.dv u hu).continuousAt.continuousWithinAt (s := Iio u)).tendsto
    apply cv.continuousWithinAt.tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT hu.1] with t ht
    exact (hl t ht).first.symm
  have h2 : Q.w u = (P.tensor u).Y (Q.x u) (Q.y u) := by
    apply tendsto_nhds_unique ((G.dw u hu).continuousAt.continuousWithinAt (s := Iio u)).tendsto
    apply cw.continuousWithinAt.tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT hu.1] with t ht
    exact (hl t ht).second.symm
  simp only [Path.state,h1,h2,hx,hy,hv.1,hv.2]

lemma through {u : ℝ} (hu : u ∈ Ioo 0 T) (hx : Q.x u = P.x u) (hy : Q.y u = P.y u) :
    EqOn Q.state P.state (Ioo 0 T) ∧ Q.x T = P.x T ∧ Q.y T = P.y T := by
  have he := G.state_unique H hu (H.pin G U Z hu hx hy)
  exact ⟨he,end_eq H.time G.xc H.xc (fun _ ht => congrArg (fun p => p.1.1) (he ht)),
    end_eq H.time G.yc H.yc (fun _ ht => congrArg (fun p => p.1.2) (he ht))⟩

end Motion

structure FirstHit (D : Euler ι) (T : ℝ) (P : Path E) : Prop extends Motion D T P where
  free : Unaligned P T
  line : P.detGram T = 0

namespace FirstHit
variable [Nonempty ι] (H : FirstHit D T P) (G : FirstHit D S Q)
include H G

lemma end_order {u : ℝ} (hu : 0 < u) (_h1 : u < T) (h2 : u < S)
    (hx : Q.x u = P.x u) (hy : Q.y u = P.y u) : T ≤ S := by
  by_contra! h
  obtain ⟨_,ha,hb⟩ := (H.toMotion.restrict G.time h.le).through
    G.toMotion (H.free.restrict h.le) G.free ⟨hu,h2⟩ hx hy
  have hp := H.free S ⟨G.time,h⟩
  have hq := G.line
  rw [Path.detGram,ha,hb] at hq
  exact hp.ne' hq

theorem same_end {u : ℝ} (hu : 0 < u) (h1 : u < T) (h2 : u < S)
    (hx : Q.x u = P.x u) (hy : Q.y u = P.y u) :
    S = T ∧ EqOn Q.state P.state (Ioo 0 T) ∧ Q.x S = P.x T ∧ Q.y S = P.y T := by
  have h := le_antisymm (G.end_order H hu h2 h1 hx.symm hy.symm) (H.end_order G hu h1 h2 hx hy)
  subst S
  exact ⟨rfl,H.toMotion.through G.toMotion H.free G.free ⟨hu,h1⟩ hx hy⟩

/-- A common interior shape fixes the ratio of the two clocks, the entire
spatial state after the appropriate similarity, and the first collinear shape. -/
theorem noncrossing {u v : ℝ} (hu : u ∈ Ioo 0 T) (hv : v ∈ Ioo 0 S)
    {R : E ≃ₗᵢ[ℝ] E} {s : ℝ} (m : Meeting P Q u v R s) :
    v^2 = s^3*u^2 ∧ S = v/u*T ∧ Meeting P Q T S R s ∧
    EqOn (Q.reframe R.symm s⁻¹ (v/u)).state P.state (Ioo 0 T) := by
  have hl := ((H.toMotion.restrict hu.1 hu.2.le).history (G.toMotion.restrict hv.1 hv.2.le)
    (H.free.restrict hu.2.le) (G.free.restrict hv.2.le) m).1
  have hp := hu.1
  have hs := m.pos
  have ha := inv_pos.mpr hs
  have hb := div_pos hv.1 hp
  have law : s⁻¹^3*(v/u)^2 = 1 := by field_simp; linarith only [hl]
  have ht := div_mul_cancel₀ v hp.ne'
  have he := mul_div_cancel₀ S hb.ne'
  have G' : FirstHit D (S/(v/u)) (Q.reframe R.symm s⁻¹ (v/u)) :=
    ⟨G.toMotion.reframe R.symm ha hb he law,G.free.reframe R.symm ha hb he, by
      rw [Path.det_scale,he,G.line,mul_zero]⟩
  have h2 : u < S/(v/u) := by rw [lt_div_iff₀ hb,mul_comm,ht]; exact hv.2
  obtain ⟨ht',hstate,hx,hy⟩ := H.same_end G' hp hu.2 h2
    (by simp [Path.reframe,ht,m.hx,hs.ne']) (by simp [Path.reframe,ht,m.hy,hs.ne'])
  refine ⟨hl,by rw [← ht',he],⟨hs,?_,?_⟩,hstate⟩
  · rw [← hx]
    simp [Path.reframe,he,hs.ne']
  · rw [← hy]
    simp [Path.reframe,he,hs.ne']

end FirstHit

end ThreeBody
