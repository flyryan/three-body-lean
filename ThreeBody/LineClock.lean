module

public import ThreeBody.DatedSnapshot

/-! # Changing the length scale of a first lineup at fixed energy -/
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
variable (P : Family E M 1)

open Binary

variable [CompleteSpace E]

def lastOn (A : Axes E) (s : Triple) (a : ℝ) :=
  P.read A zero_lt_one (a • s)

lemma last_eq (A : Axes E) (hs : Reachable E M 1 (a • s)) :
    (P.lastOn A s a).2 = 1 ∧ firstMap (P.lastOn A s a).1 = a • s := by
  obtain ⟨X,hX⟩ := hs
  have he : P.lastOn A s a = (X,1) := by
    rw [lastOn,← hX,← P.sample_end X,P.read_unique]
  rw [he]
  exact ⟨rfl,hX⟩

lemma last_sample (A : Axes E) (hs : Reachable E M 1 (a • s)) :
    P.sample (P.lastOn A s a) = a • s := by
  obtain ⟨X,hX⟩ := hs
  exact P.read_spec _ _ ⟨(X,1),(P.sample_end X).trans hX⟩

lemma last_cont (A : Axes E) {D : Set ℝ} (hs : ∀ a ∈ D, Reachable E M 1 (a • s)) :
    ContinuousOn (P.lastOn A s) D := by
  have hc : ContinuousOn (fun x => (P.lastOn A s x).1) D := by
    apply (first_embedding M 1).continuousOn_iff.mpr
    apply (show Continuous (fun x : ℝ => x • s) from continuous_id.smul continuous_const).continuousOn.congr
    exact fun _ h => (P.last_eq A (hs _ h)).2
  apply (hc.prodMk (continuousOn_const (c := (1:unitInterval)))).congr
  intro a ha
  exact Prod.ext rfl (P.last_eq A (hs _ ha)).1

theorem line_duration (A : Axes E) (hs : ∀ a ∈ Ioc 0 b, Reachable E M 1 (a • s))
    (hb : 0 < b) (ht : 0 < T) (hw : timeBound M 1 ≤ factor b * T) :
    ∃ q v : ℝ → Bodies E, FirstContact M T q v ∧ distances (q T) = s := by
  let R := family A M 1
  have hz := (R.clock_mem (R.lastOn A s b)).2.trans ((R.cap _).le.trans hw)
  obtain ⟨a,ha,he⟩ := R.match_clock s hb T _ (R.last_cont A hs)
    (fun _ h => R.last_sample A (hs _ h)) hz
  let X := (R.lastOn A s a).1
  obtain ⟨he₁,he₂⟩ := R.last_eq A (hs a ha)
  have hu : R.T X = factor a * T := by
    rw [← he,clock,he₁]
    exact (one_mul _).symm
  have H := R.path X
  have hg : distances (R.q X (R.T X)) = a • s := (R.at_end X).trans he₂
  rw [hu] at H hg
  exact ⟨_,_,scaled_first ha.1 ht H,scaled_finish ha.1 hg⟩

end Family

end Slice

end ThreeBody.Release
