module

public import LineBridge.Edge

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Strait Beam

/-- Normalize the last basis vector by the response to the third ordinary moment. -/
def Z (U V : ℝ) (i : Label) := depth U V/xp U V*endVec i

def mixed (U V : ℝ) (b : ℕ) := mean (mass U V) (X U V)
    (fun i j=>rel (X U V) (T U V) i j^b*rel (X U V) (Z U V) i j)

lemma mixed_scales (b : ℕ) :
    mixed U V b=(fun i=>(size U V^3/scale U V*(size U V/bump U V)^b*
      (depth U V/xp U V))*rawZ U V b i) := by
  funext i
  simp only [mixed,mean,rawZ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold T Z mass
  rw [rel_scale,pull_scale,mul_pow,rel_scale]
  unfold delta piece
  ring

open LineSign.Pencil

lemma mixed_row (h : Site U V) (b : ℕ) :
    mixed U V b=(fun i=>(depth U V/(xp U V*scale U V*bump U V^b))*tab U V (wall b) i) := by
  have g:=size_pos h.left h.pos
  have n:=h.bump_pos
  have k:=h.xp_ne
  have l:=h.scale_pos
  funext i
  rw [mixed_scales,←wall_eq h,div_pow,pow_add]
  field_simp

lemma wall0 (h : Site U V) : measure (W U V) (tab U V (wall 0))=
    -(xp U V*scale U V*atPoint U V Pencil.k) := by
  have k : atPoint U V (pair (wall 0)+p*lift*Pencil.k)=0:=Scheme.zero edge0 U V
  rw [Read.add,pair_val _ h.left,Read.mul,Read.mul,stretch_v,pv h.left,add_eq_zero_iff_eq_neg] at k
  exact k

lemma wall1 (h : Site U V) : measure (W U V) (tab U V (wall 1))=
    -(xp U V*scale U V*bump U V*atPoint U V Pencil.j) := by
  have k : atPoint U V (pair (wall 1)+p*lift*step*Pencil.j)=0:=Scheme.zero edge1 U V
  rw [Read.add,pair_val _ h.left,Read.mul,Read.mul,Read.mul,stretch_v,pv h.left,step_val,
    add_eq_zero_iff_eq_neg] at k
  exact k

lemma last_zero (h : Site U V) :
    measure (W U V) (mixed U V 0)/depth U V= -atPoint U V Pencil.k := by
  have n:=h.depth_ne
  have d:=h.xp_ne
  have s:=h.scale_pos
  rw [mixed_row h,measure_scale,wall0 h,pow_zero,mul_one]
  field_simp

lemma last_one (h : Site U V) :
    measure (W U V) (mixed U V 1)/depth U V= -atPoint U V Pencil.j := by
  have n:=h.depth_ne
  have d:=h.xp_ne
  have s:=h.scale_pos
  have l:=h.bump_pos
  rw [mixed_row h,measure_scale,wall1 h,pow_one]
  field_simp

end LineBridge
