module

public import ThreeBody.OpenFlow
public import ThreeBody.DatedCollision
public import ThreeBody.Area

/-! # The joint Newton and Riccati equations remain smooth at a line of distinct bodies -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Sundman

abbrev Bundle (E : Type*) := State E × Triple

def encode (R : Form) : Triple := (R.a,R.b,R.c)
def decodeR (s : Triple) : Form := ⟨s.1,s.2.1,s.2.2⟩

def loadAt (F : Gaps) (Q : Bodies E) : Form :=
  F.frame.force (F.project Q).1 (F.project Q).2

def joint (M : Masses) (F : Gaps) (z : Bundle E) : Bundle E :=
  (field M z.1,encode ((decodeR z.2).flow (loadAt F z.1.1)))

def safe (z : Bundle E) := regular z.1

omit [InnerProductSpace ℝ E] in
lemma safe_near (z : Bundle E) (h : safe z) : ∀ᶠ w in 𝓝 z, safe w :=
  (continuous_fst.tendsto z).eventually (regular_near h)

lemma project_smooth (F : Gaps) (Q : Bodies E) : ContDiffAt ℝ 1 F.project Q := by
  unfold Gaps.project Gaps.x Gaps.y leftGap rightGap
  fun_prop

lemma load_smooth (F : Gaps) (ho : ordinary Q) :
    ContDiffAt ℝ 1 (fun p => encode (loadAt F p)) Q := by
  have hd := project_smooth F Q
  have hh := regular_columns F ho
  have hw (i) : ContDiffAt ℝ 1
      (fun p => F.frame.lam (F.project p).1 (F.project p).2 i) Q := by
    have he := (hd.fst.add (contDiffAt_const.smul hd.snd)).norm ℝ
      (norm_pos_iff.mp (hh i))
    exact contDiffAt_const.div (he.pow 3) (pow_ne_zero _ (hh i).ne')
  simp only [encode,loadAt,Euler.force]
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · exact ContDiffAt.sum (fun i _ => hw i)
  · exact ContDiffAt.sum (fun i _ => (hw i).mul contDiffAt_const)
  exact ContDiffAt.sum (fun i _ => (hw i).mul contDiffAt_const)

lemma joint_smooth (M : Masses) (F : Gaps) (z : Bundle E) (hz : safe z) :
    ContDiffAt ℝ 1 (joint M F) z := by
  have hl := (load_smooth F (Q := z.1.1) hz).comp z
    (show ContDiffAt ℝ 1 (fun w : Bundle E => w.1.1) z by fun_prop)
  apply ContDiffAt.prodMk ((field_regular (V := z.1.2) M hz).comp z contDiffAt_fst)
  have h₁ := hl.fst
  have h₂ := hl.snd.fst
  have h₃ := hl.snd.snd
  simp only [Function.comp_def,encode] at h₁ h₂ h₃
  simp only [encode,Form.flow,Form.sq,decodeR]
  fun_prop

def origin (Q : Bodies E) : Bundle E := ((Q,0),0)

omit [InnerProductSpace ℝ E] in
lemma origin_cont : Continuous (origin (E := E)) := by unfold origin;fun_prop

def pair (F : Gaps) (q v : ℝ → Bodies E) (s : ℝ) : Bundle E :=
  (phase q v s,encode ((massColumns F q v).tensor s))

lemma pair_zero (H : Contact M T q v) (F : Gaps) : pair F q v 0 = origin (q 0) := by
  have hp := H.column_rest F
  simp [pair,origin,phase,encode,Path.tensor,hp.1,hp.2,H.rest]

end Edge

end ThreeBody.Release
