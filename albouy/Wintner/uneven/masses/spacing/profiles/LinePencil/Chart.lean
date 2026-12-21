module

public import LineMoment.Net
public import LineSign.View

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open LineSign LineSign.Pencil
variable {U V : ℝ}

def xp (U V : ℝ) := (1+U)*D U V-A U V-U*B U V
def xq (U V : ℝ) := F U V-A U V-(U+V)*(B U V-D U V)

lemma av : atPoint U V Pencil.a=A U V := by
  have g:=Scheme.identified aEntry U V
  change atPoint U V Pencil.a*atPoint U V 1=atPoint U V ca at g
  norm_num only [ca,Pencil.L,Pencil.R,Pencil.K,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,Nat.cast_one,mul_one] at g
  exact g

lemma bv : atPoint U V cb=B U V := by
  norm_num only [cb,Pencil.L,Pencil.R,Pencil.K,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,Nat.cast_one]
  rfl

lemma cv : atPoint U V Pencil.c=C U V := by
  have g:=Scheme.identified cEntry U V
  change atPoint U V Pencil.c*atPoint U V 1=atPoint U V cc at g
  norm_num only [cc,Pencil.L,Pencil.R,Pencil.K,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,Nat.cast_one,mul_one] at g
  exact g

lemma dv (hu : 0<U) : atPoint U V Pencil.d=D U V := by
  have g:=Scheme.identified dEntry U V
  change atPoint U V Pencil.d*atPoint U V Pencil.L=atPoint U V dTop at g
  norm_num only [dTop,Pencil.L,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,av,bv,Nat.cast_one] at g
  apply mul_left_cancel₀ (show LineMoment.L U≠0 by unfold LineMoment.L; positivity)
  rw [across,mul_comm]
  exact g

lemma fv : atPoint U V Pencil.f=F U V := by
  rw [Pencil.f, Read.sub,Read.add,av,cv,bv]
  rfl

lemma pv (hu : 0<U) : atPoint U V Pencil.p=xp U V := by
  have g:=Scheme.identified pEntry U V
  change atPoint U V Pencil.p*atPoint U V 1=atPoint U V p0 at g
  norm_num only [p0,Read.sub,Read.add,Read.mul,Read.number,Read.first,
    Nat.cast_one,mul_one,av,bv,dv hu] at g
  exact g

lemma qv (hu : 0<U) : atPoint U V Pencil.q=xq U V := by
  have g:=Scheme.identified qEntry U V
  change atPoint U V Pencil.q*atPoint U V 1=atPoint U V q0 at g
  norm_num only [q0,Read.sub,Read.add,Read.mul,Read.number,Read.first,Read.second,
    Nat.cast_one,mul_one,av,bv,dv hu,fv] at g
  exact g

lemma negative (hu : 0<U) (hv : 0<V) : C U V<0 := by
  have x:=Read.pos plain_negc (Gates.positive hu hv)
  rwa [Read.neg,cv,neg_pos] at x

lemma steeper (hu : 0<U) (hv : 0<V) : xp U V<0 := by
  have x:=Read.pos plain_negp (Gates.positive hu hv)
  rwa [Read.neg,pv hu,neg_pos] at x

end LinePencil
