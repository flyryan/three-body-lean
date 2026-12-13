module

public import ThreeBody.ReleaseSample
public import ThreeBody.HillClosure

/-! # Stopping at a fixed value of inertia, with clipping at the endpoints -/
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

open Hill

def size (x : Domain E M h × unitInterval) := inertia M (P.sample x)

lemma size_eq (x : Domain E M h × unitInterval) :
    P.size x = M.spread (P.q x.1 (P.clock x)) := inertia_eq M _

lemma size_cont [CompleteSpace E] (hh : 0 < h) : Continuous P.size := by
  have hc : Continuous (inertia M) := by unfold inertia;fun_prop
  exact hc.comp (P.sample_cont hh)

lemma size_strict (X : Domain E M h) : StrictAnti (fun u => P.size (X,u)) := by
  intro a b he
  change P.size (X,b) < P.size (X,a)
  rw [P.size_eq,P.size_eq]
  exact (P.path X).shrinks (P.clock_mem (X,a)) (P.clock_mem (X,b))
    (mul_lt_mul_of_pos_right he (P.positive_time X))

def clip (I : ℝ) (X : Domain E M h) := max (P.size (X,1)) (min I (P.size (X,0)))

lemma bounds (I : ℝ) (X : Domain E M h) :
    P.clip I X ∈ Icc (P.size (X,1)) (P.size (X,0)) :=
  ⟨le_max_left _ _,max_le ((P.size_strict X).antitone (show (0:unitInterval) ≤ 1 from zero_le_one))
    (min_le_right _ _)⟩

variable [CompleteSpace E]

lemma selected_exists (hh : 0 < h) (I : ℝ) (X : Domain E M h) :
    ∃ u : unitInterval, P.size (X,u) = P.clip I X := by
  have hc : Continuous (fun u : unitInterval => P.size (X,u)) :=
    (P.size_cont hh).comp (continuous_const.prodMk continuous_id)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (a := (0:unitInterval)) (b := 1)
    zero_le_one hc.continuousOn (P.bounds I X)
  exact ⟨s,hs⟩

def selected (hh : 0 < h) (I : ℝ) (X : Domain E M h) : unitInterval :=
  Classical.choose (P.selected_exists hh I X)

lemma selected_size (hh : 0 < h) (I : ℝ) (X : Domain E M h) :
    P.size (X,P.selected hh I X) = P.clip I X :=
  Classical.choose_spec (P.selected_exists hh I X)

theorem selected_cont (hh : 0 < h) (I : ℝ) : Continuous (P.selected hh I) := by
  have hc : Continuous (P.clip I) :=
    ((P.size_cont hh).comp (continuous_id.prodMk continuous_const)).max
      (continuous_const.min ((P.size_cont hh).comp (continuous_id.prodMk continuous_const)))
  have he : (P.selected hh I).graph =
      {x | P.size x = P.clip I x.1} := by
    ext ⟨X,u⟩
    change P.selected hh I X = u ↔ P.size (X,u) = P.clip I X
    rw [← P.selected_size hh I X]
    exact (P.size_strict X).injective.eq_iff.symm.trans (by simp [eq_comm])
  exact continuous_of_isClosed_graph (he.symm ▸ isClosed_eq (P.size_cont hh)
    (hc.comp continuous_fst))

def atLevel (hh : 0 < h) (I : ℝ) (X : Domain E M h) :=
  P.sample (X,P.selected hh I X)

theorem level_cont (hh : 0 < h) (I : ℝ) : Continuous (P.atLevel hh I) :=
  (P.sample_cont hh).comp (continuous_id.prodMk (P.selected_cont hh I))

lemma level_size (hh : 0 < h) (I : ℝ) (X : Domain E M h) :
    inertia M (P.atLevel hh I X) = P.clip I X := P.selected_size hh I X

end Family

end Slice

end ThreeBody.Release
