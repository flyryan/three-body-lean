module

public import ThreeBody.LaunchLimit

/-! # A continuous launch vector for every noncollinear target and positive time -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E} {Z : ℕ → Path E} {M : ℝ}


/-- Two independent position columns and a positive time. -/
abbrev Request (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {z : (E × E) × ℝ // independent z.1.1 z.1.2 ∧ 0 < z.2}

theorem launch_graph [ProperSpace E] (D : Euler ι) :
    ∃ v : Request E → E × E, Continuous v ∧
      ∀ z : Request E, ∀ w, DirectLaunch D z.val.1.1 z.val.1.2 z.val.2 w ↔ w = v z := by
  choose R H hx hy using fun z : Request E => Flight.exists_at D z.property.1 z.property.2
  refine ⟨fun z => (-(R z).v z.val.2,-(R z).w z.val.2),?_,?_⟩
  · apply continuous_iff_seqContinuous.mpr
    intro u z hu
    have hl := (continuous_subtype_val.tendsto z).comp hu
    have hv := Flight.launch_limit (fun n => H (u n)) (H z) hl.snd_nhds
      (by simp only [hx]; exact hl.fst_nhds.fst_nhds)
      (by simp only [hy]; exact hl.fst_nhds.snd_nhds)
    exact hv.fst_nhds.neg.prodMk_nhds hv.snd_nhds.neg
  intro z w
  have hs : DirectLaunch D z.val.1.1 z.val.1.2 z.val.2
      (-(R z).v z.val.2,-(R z).w z.val.2) := ⟨R z,H z,hx z,hy z,rfl⟩
  exact ⟨fun hw => (direct_time D z.property.1 z.property.2).unique hw hs,fun he => he.symm ▸ hs⟩

/-- A family using physical duration as its parameter. Only positive times are used. -/
structure Schedule (D : Euler ι) (p q : E) (R : ℝ → Path E) : Prop where
  valid : ∀ T > 0, Flight D T (R T)
  x : ∀ T > 0, (R T).x T = p
  y : ∀ T > 0, (R T).y T = q

theorem schedule_exists [ProperSpace E] (D : Euler ι) (hp : independent p q) :
    ∃ R : ℝ → Path E, Schedule D p q R := by
  have h (t : ℝ) : ∃ P : Path E, 0 < t → Flight D t P ∧ P.x t = p ∧ P.y t = q := by
    by_cases ht : 0 < t
    · obtain ⟨P,hP⟩ := Flight.exists_at D hp ht
      exact ⟨P,fun _ => hP⟩
    exact ⟨⟨0,0,0,0⟩,fun h => False.elim (ht h)⟩
  choose R H using h
  exact ⟨R,fun t ht => (H t ht).1,fun t ht => (H t ht).2.1,fun t ht => (H t ht).2.2⟩

def energyCurve (D : Euler ι) (R : ℝ → Path E) (t : ℝ) := (R t).h D t
def radialCurve (R : ℝ → Path E) (t : ℝ) := (R t).radial t

namespace Schedule
variable {R : ℝ → Path E} (A : Schedule D p q R)
include A

lemma observed [ProperSpace E] :
    ContinuousOn (fun t => (energyCurve D R t,radialCurve R t)) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_seqContinuous.mpr
  intro u z hu
  have h := A.valid z.val z.property
  have h1 (n : ℕ) := A.valid (u n).val (u n).property
  have ht := (continuous_subtype_val.tendsto z).comp hu
  have hx : Tendsto (fun n => (R (u n).val).x (u n).val) atTop (𝓝 ((R z.val).x z.val)) := by
    simpa only [A.x _ z.property] using
      (tendsto_const_nhds (x := p)).congr' (Eventually.of_forall
        (fun n : ℕ => (A.x (u n).val (u n).property).symm))
  have hy : Tendsto (fun n => (R (u n).val).y (u n).val) atTop (𝓝 ((R z.val).y z.val)) := by
    simpa only [A.y _ z.property] using
      (tendsto_const_nhds (x := q)).congr' (Eventually.of_forall
        (fun n : ℕ => (A.y (u n).val (u n).property).symm))
  have hf := Flight.launch_limit h1 h ht hx hy
  have hv := hf.fst_nhds
  have hw := hf.snd_nhds
  exact (Path.end_h hx hy hv hw h.end_reg).prodMk_nhds
    ((hx.inner hv).add (hy.inner hw))

end Schedule

end ThreeBody
