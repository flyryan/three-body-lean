module

public import ThreeBody.ReleaseSpacing

/-! # Continuity at a variable fraction of the first fall, up to either endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

def clock (x : Domain E M h × unitInterval) := x.2.val * P.T x.1

lemma clock_mem (x : Domain E M h × unitInterval) : P.clock x ∈ Icc 0 (P.T x.1) :=
  ⟨mul_nonneg x.2.property.1 (P.positive_time _).le,
    mul_le_of_le_one_left (P.positive_time _).le x.2.property.2⟩

lemma clock_start (X : Domain E M h) : P.clock (X,0) = 0 := zero_mul _

lemma clock_end (X : Domain E M h) : P.clock (X,1) = P.T X := one_mul _

def sample (x : Domain E M h × unitInterval) := distances (P.q x.1 (P.clock x))

lemma sample_start (X : Domain E M h) : P.sample (X,0) = X.val := by
  rw [sample,clock_start]
  exact P.data X

lemma sample_end [CompleteSpace E] (X : Domain E M h) : P.sample (X,1) = firstMap X := by
  rw [sample,clock_end]
  exact P.at_end X

variable [CompleteSpace E]

lemma clock_cont : Continuous P.clock :=
  (continuous_subtype_val.comp continuous_snd).mul (P.duration_continuous.comp continuous_fst)

lemma nearby_reference (x : Domain E M h × unitInterval) :
    ∃ u : Domain E M h → ℝ, Continuous u ∧ u x.1 = P.clock x ∧
      (∀ᶠ y in 𝓝 x.1, u y ∈ Icc 0 (P.T y)) ∧
      ContinuousAt (fun y => distances (P.q y (u y))) x.1 := by
  obtain ⟨hl,hr⟩ := P.clock_mem x
  rcases hr.eq_or_lt with ho|ho
  · refine ⟨P.T,P.duration_continuous,ho.symm,
      Eventually.of_forall (fun _ => right_mem_Icc.mpr (P.positive_time _).le),?_⟩
    simp_rw [P.at_end]
    exact (firstMap_continuous M h).continuousAt
  exact ⟨fun _ => P.clock x,continuous_const,rfl,
    ((P.duration_continuous.tendsto x.1).eventually (lt_mem_nhds ho)).mono
      (fun _ hs => ⟨hl,hs.le⟩),distances_cont.continuousAt.comp
        (f := fun y => P.q y (P.clock x)) (P.fixed_limit ⟨hl,ho⟩)⟩

theorem sample_cont (hh : 0 < h) : Continuous P.sample := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨u,hc,he,hs,ht⟩ := P.nearby_reference x
  have ha := ht.tendsto.comp (continuous_fst.tendsto x)
  have hb := ((P.clock_cont.tendsto x).sub ((hc.comp continuous_fst).tendsto x)).abs.mul_const
    (lengthCost M h)
  have hw : (u ∘ Prod.fst) x = P.clock x := he
  rw [hw,sub_self,abs_zero,zero_mul] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz := half_pos hε
  filter_upwards [(continuous_fst.tendsto x).eventually hs,
    hb.eventually (gt_mem_nhds (pow_pos hz 2)),Metric.tendsto_nhds.mp ha _ hz] with y hy h₁ h₂
  have h₃ : dist (P.sample y) (distances (P.q y.1 (u y.1))) < ε/2 :=
    lt_of_pow_lt_pow_left₀ 2 hz.le ((P.distance_cost hh hy (P.clock_mem y)).trans_lt h₁)
  change dist (distances (P.q y.1 (u y.1))) (distances (P.q x.1 (u x.1))) < ε/2 at h₂
  rw [he] at h₂
  exact (dist_triangle _ (distances (P.q y.1 (u y.1))) _).trans_lt (by
    change dist (P.sample y) (distances (P.q y.1 (u y.1))) +
      dist (distances (P.q y.1 (u y.1))) (distances (P.q x.1 (P.clock x))) < ε
    linarith only [h₃,h₂])

end Family

end Slice

end ThreeBody.Release
