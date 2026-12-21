module

public import LinePencil.Candidate
public import LineSign.Separation

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open LineSign LineSign.Pencil
variable {U V : ℝ} {m : Label→ℝ}

def size (U V : ℝ) := U*V*(1+U)*(U+V)*(1+U+V)
def base (U V : ℝ) := U*V*(1+U)*(U+V)
def bump (U V : ℝ) := base U V*U*V
lemma base_pos (hu : 0<U) (hv : 0<V) : 0<base U V:=by unfold base; positivity
lemma size_pos (hu : 0<U) (hv : 0<V) : 0<size U V:=by unfold size; positivity
lemma size_v : atPoint U V gap=size U V := by
  norm_num only [Pencil.gap,size,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,Nat.cast_one]

lemma stretch_v : atPoint U V Pencil.lift=base U V*(size U V)^2 := by
  norm_num only [Pencil.lift,height,base,Read.mul,Read.add,Read.first,Read.second,Read.number,
    Nat.cast_one,Read.pow,size_v]

lemma lambda :
    atPoint U V Pencil.l*(base U V*size U V^2)=
    (force U V 0 (ray U V) 0-force U V 0 (ray U V) 1)*size U V := by
  have g:=Scheme.identified lValue U V
  change atPoint U V Pencil.l * atPoint U V lBot=atPoint U V lTop at g
  rw [lBot,lTop,stretch_v,Read.mul,Read.sub,size_v] at g
  unfold ray
  rw [←force_table]
  exact g

lemma inner_pos (hu : 0<U) (hv : 0<V) :
    0<force U V 0 (ray U V) 0-force U V 0 (ray U V) 1 := by
  have d:=Read.pos plain_l (Gates.positive hu hv)
  have e:=base_pos hu hv
  have f:=size_pos hu hv
  apply pos_of_mul_pos_left _ f.le
  rw [←lambda]
  positivity

theorem mass_scale (hu : 0<U) (hv : 0<V) (ready : check U V m=0)
    (attract : 0<force U V 0 m 0-force U V 0 m 1)
    (span : ∃ r s : ℝ, ∀ i,m i=r*W U V i+s*WH U V i) :
    ∃ α : ℝ, 0<α ∧ ∀ i, m i=α*ray U V i := by
  obtain ⟨α,h⟩:=mass_ray hu hv ready span
  rw [force_scale h,force_scale h,←mul_sub] at attract
  exact ⟨α,pos_of_mul_pos_left attract (inner_pos hu hv).le,h⟩

theorem test (hv : 1<V) (hu : 0<U) (hm : ∀ i,0<m i)
    (ready : check U V m=0) (attract : 0<force U V 0 m 0-force U V 0 m 1)
    (span : ∃ r s : ℝ, ∀ i,m i=r*W U V i+s*WH U V i) :
    0<atPoint U V flat ∧ ∀ x : ℝ, 0<quadratic U V x ∨ cubic U V x<0 := by
  obtain ⟨α,d,h⟩:=mass_scale hu (zero_lt_one.trans hv) ready attract span
  have l (i : Label) : 0≤ray U V i := by
    have k:=hm i
    rw [h] at k
    exact (pos_of_mul_pos_right k d.le).le
  exact separation hu hv (l 0) (l 2)

end LinePencil
