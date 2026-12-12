module

public import ThreeBody.Boundary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Every point of the shape disk other than its pole lies on a first-alignment arc -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
abbrev DiskPoint := ℝ × ℝ
def pole : DiskPoint := (1/2,0)
def radius2 (z : DiskPoint) := (z.1-1/2)^2 + z.2^2
def Equator (z : DiskPoint) := radius2 z = 1/4
def Interior (z : DiskPoint) := radius2 z < 1/4

variable {z : DiskPoint}

lemma equator_lift (h : Equator z) : ∃ a b : ℝ, a^2+b^2 = 1 ∧ a^2 = z.1 ∧ a*b = z.2 := by
  unfold Equator radius2 at h
  have hh : z.2^2 = z.1*(1-z.1) := by linarith only [h]
  have hn : 0 ≤ z.1 := by linarith only [h,sq_nonneg z.1,sq_nonneg z.2]
  rcases hn.eq_or_lt with he|he
  · have hz : z.2 = 0 := sq_eq_zero_iff.mp (by rw [hh,← he]; ring)
    exact ⟨0,1,by norm_num,by rw [← he]; norm_num,by rw [hz]; norm_num⟩
  have hp := Real.sqrt_pos.mpr he
  refine ⟨Real.sqrt z.1,z.2/Real.sqrt z.1,?_,Real.sq_sqrt hn,mul_div_cancel₀ _ hp.ne'⟩
  rw [div_pow,Real.sq_sqrt hn,hh,mul_div_cancel_left₀ _ he.ne']
  ring

lemma interior_lift (h : Interior z) : ∃ a c d : ℝ, a^2+(c^2+d^2) = 1 ∧
    a^2 = z.1 ∧ a*c = z.2 ∧ 0 < a^2*(c^2+d^2) - (a*c)^2 := by
  unfold Interior radius2 at h
  have hn : 0 < z.1 := by linarith only [h,sq_nonneg z.1,sq_nonneg z.2]
  have hp := Real.sqrt_pos.mpr hn
  let a := Real.sqrt z.1
  let c := z.2/a
  have ha : a^2 = z.1 := Real.sq_sqrt hn.le
  have hc : a*c = z.2 := mul_div_cancel₀ _ hp.ne'
  have hd : 0 ≤ 1-z.1-c^2 := by
    apply le_of_mul_le_mul_left _ hn
    have hi : z.1*c^2 = z.2^2 := by rw [← ha,← mul_pow,hc]
    linarith only [h,hi]
  refine ⟨a,c,Real.sqrt (1-z.1-c^2),?_,ha,hc,?_⟩
  · rw [Real.sq_sqrt hd,ha]
    ring
  rw [Real.sq_sqrt hd,hc,ha]
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ} {e u : E}

lemma shape_at (hx : ‖P.x T‖^2 = z.1) (hi : P.I T = 1)
    (hy : ⟪P.x T,P.y T⟫ = z.2) : P.shape T = z := by
  simp only [Path.shape,hi,hx,hy,div_one,Prod.mk.eta]

lemma rim (H : FirstHit equal T P) : Equator (P.shape T) := by
  unfold Equator radius2
  rw [shape_identity H.end_positive,H.end_area]
  norm_num

lemma interior (H : FirstHit equal T P) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    Interior (P.shape s) := by
  unfold Interior radius2
  rw [shape_identity (H.I_pos hs)]
  linarith only [(H.shape_bounds H.free hs).1]

variable [ProperSpace E] (B : BasisPair e u)
include B

theorem reach_rim (h : Equator z) :
    ∃ T, ∃ P : Path E, FirstHit equal T P ∧ P.shape T = z := by
  obtain ⟨a,b,h1,h2,h3⟩ := equator_lift h
  obtain ⟨T,P,H,hx,hy⟩ := B.hit (a := a) (b := b) (by rw [h1]; exact one_pos)
  refine ⟨T,P,H,shape_at ?_ ?_ ?_⟩ <;>
    simp only [Path.I,hx,hy,norm_smul,Real.norm_eq_abs,sq_abs,B.first,one_pow,mul_one,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] <;> first | assumption | exact (mul_comm _ _).trans h3

theorem reach_interior (h : Interior z) (hne : z ≠ pole) :
    ∃ T, ∃ P : Path E, FirstHit equal T P ∧ ∃ s ∈ Ioo 0 T, P.shape s = z := by
  obtain ⟨a,c,d,h1,h2,h3,hd⟩ := interior_lift h
  obtain ⟨hx,hy,hxy⟩ := B.gram a 0 c d
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hx hxy
  let p := a • e + (0:ℝ) • u
  let q := c • e + d • u
  have hp : independent p q := by unfold independent p q; rw [hx,hy,hxy]; exact hd
  obtain ⟨S,Q,G,he,hf⟩ := exact_open hp
  have F := G.limitArc.motion
  have H := G.physical_free
  let R := Q.physical S
  have hu : R.x S = p := (Q.x_end G.time).trans he
  have hv : R.y S = q := (Q.y_end G.time).trans hf
  have hg : 0 < R.detGram S := by rw [Path.detGram,hu,hv]; exact hp
  obtain ⟨L,hs,W,J,U,hw⟩ := F.prolong H hg
  have hwx : W.x S = p :=
    (end_eq G.time (J.restrict G.time hs.le).xc F.xc
      (fun _ ht => congrArg (fun x => x.1.1) (hw ht))).trans hu
  have hwy : W.y S = q :=
    (end_eq G.time (J.restrict G.time hs.le).yc F.yc
      (fun _ ht => congrArg (fun x => x.1.2) (hw ht))).trans hv
  have hwz : W.shape S = z := by
    apply shape_at
    · rw [hwx]; exact hx.trans h2
    · rw [Path.I,hwx,hwy]
      unfold p q
      rw [hx,hy,h1]
    rw [hwx,hwy]
    exact hxy.trans h3
  have ht : S ∈ Ioo 0 L := ⟨G.time,hs⟩
  have hz : W.zeta S < 1 := lt_of_le_of_ne (J.shape_bounds U ht).2.1
    (fun he => hne (hwz.symm.trans (pole_shape (J.I_pos ht) he)))
  obtain ⟨T,P,hl,_,K,hr,_,_⟩ := J.first_hit U ht hz
  refine ⟨T,P,K,S,⟨G.time,hs.trans_le hl⟩,?_⟩
  have hh := hr ht
  simp only [Path.state,Prod.mk.injEq] at hh
  simpa only [Path.shape,Path.I,hh.1.1,hh.1.2] using hwz

omit B [ProperSpace E] in
theorem plane_pair : BasisPair (EuclideanSpace.single (0 : Fin 2) (1:ℝ))
    (EuclideanSpace.single (1 : Fin 2) (1:ℝ)) := by
  have h : Orthonormal ℝ (fun i : Fin 2 => EuclideanSpace.single i (1:ℝ)) :=
    EuclideanSpace.orthonormal_single
  exact ⟨h.1 0,h.1 1,h.2 (by decide : (0 : Fin 2) ≠ 1)⟩

end Shapes

end ThreeBody
