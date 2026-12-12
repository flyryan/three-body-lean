module

public import ThreeBody.MeasuredShape

/-! # From triples in physical space to equal-mass shape histories -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

def reduce (q v : ℝ → Bodies E) : Path E :=
  ⟨fun t => (basis.project (q t)).1,fun t => (basis.project (q t)).2,
   fun t => (basis.project (v t)).1,fun t => (basis.project (v t)).2⟩

lemma read_shape (q v : ℝ → Bodies E) (t : ℝ) : (reduce q v).shape t = view (q t) :=
  (view_project (q t)).symm

lemma gram_nonneg (P : Path E) (t : ℝ) : 0 ≤ P.detGram t := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (P.x t) (P.y t)) 2
  rw [sq_abs,mul_pow] at h
  exact sub_nonneg.mpr h

lemma read_triangle (q v : ℝ → Bodies E) (t : ℝ) :
    0 < (reduce q v).detGram t ↔ triangle (q t) := basis.triangle_iff _

lemma read_line (q v : ℝ → Bodies E) (t : ℝ) :
    (reduce q v).detGram t = 0 ↔ lineup (q t) := by
  rw [line_iff,←read_triangle q v,not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (gram_nonneg _ _)⟩

namespace Eject
variable (H : Eject reference T q v)
include H

lemma collision : basis.project (q 0) = (0,0) := by
  simp [Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap,H.start.1,H.start.2]

lemma free : Unaligned (reduce q v) T :=
  fun s hs => (read_triangle q v s).mpr (H.rank s hs)

theorem motion : Motion equal T (reduce q v) := by
  have hc := basis.project_cont.comp_continuousOn H.positions
  have hq := H.collision
  refine ⟨H.time,congrArg Prod.fst hq,congrArg Prod.snd hq,hc.fst,hc.snd,
    fun t ht => ((basis.triangle_iff _).mpr (H.rank t ht)).regular _,
    fun t ht => (basis.project_deriv (H.speed t ht)).fst,
    fun t ht => (basis.project_deriv (H.speed t ht)).snd,?_,?_,?_⟩
  · intro t ht
    have hh := basis.project_deriv (H.newton t ht)
    rw [Uniform.project_accel] at hh
    exact hh.fst
  · intro t ht
    have hh := basis.project_deriv (H.newton t ht)
    rw [Uniform.project_accel] at hh
    exact hh.snd
  intro t ht
  have hz := H.zero t ht
  rw [energy,launchEnergy] at hz
  simp only [Path.energy2,reduce]
  linarith only [hz]

theorem hit (hl : lineup (q T)) : FirstHit equal T (reduce q v) :=
  ⟨H.motion,H.free,(read_line q v T).mpr hl⟩

end Eject

/-- Time in a physical history is the fraction of the travel time up to
the first alignment. The two constant extensions just fix a convention
for equality of functions on the real line. -/
def record (T : ℝ) (q : ℝ → Bodies E) (s : ℝ) : DiskPoint :=
  if s ≤ 0 then pole else if s < 1 then view (q (T*s)) else view (q T)

def Observed (U : Units) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → DiskPoint) :=
  ∃ T, ∃ q v : ℝ → Bodies E, Eject U.bodies T q v ∧ lineup (q T) ∧ f = record T q

lemma read_record (U : Units) (q v : ℝ → Bodies E) (T : ℝ) :
    record T q = curve (U.rate*T) (reduce (standard U q) (standardV U v)) := by
  funext s
  simp only [record,curve,read_shape,standard,mul_assoc,
    inv_mul_cancel_left₀ U.rate_pos.ne']

theorem Observed.history {f : ℝ → DiskPoint} (H : Observed U E f) : History E f := by
  obtain ⟨T,q,v,H,hl,rfl⟩ := H
  have he := H.normalize
  refine ⟨_,_,he.hit ?_,read_record U q v T⟩
  simpa only [standard,inv_mul_cancel_left₀ U.rate_pos.ne'] using hl

end Uniform

end ThreeBody
