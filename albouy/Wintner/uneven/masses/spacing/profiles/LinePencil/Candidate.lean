module

public import LinePencil.Force

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open LineSign LineSign.Pencil
variable {U V : ℝ}

lemma weights_tab (hu : 0<U) : tab U V Pencil.weights=W U V := by
  norm_num only [tab,Pencil.weights,W,LineMoment.weights,Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,Read.neg,
    pv hu,qv hu,Nat.cast_one]

lemma products_tab (hu : 0<U) : tab U V products=WH U V := by
  funext i
  unfold WH
  rw [←weights_tab hu]
  rcases labels i with rfl|rfl|rfl|rfl <;>
    norm_num only [tab,products,heights,Pencil.K,dTop,LineMoment.K,Matrix.cons_val,
      Read.sub,Read.add,Read.mul,Read.pow,Read.number,Read.first,Read.second,av,bv,fv,Nat.cast_one,Nat.cast_zero,mul_zero]
  exact mul_assoc _ _ _

lemma test_weights (hu : 0<U) : check U V (W U V)=atPoint U V t*xp U V := by
  have l:=Scheme.identified tEntry U V
  change atPoint U V t * atPoint U V Pencil.p=atPoint U V tu at l
  rw [tu,pv hu,check_defect,weights_tab hu] at l
  exact l.symm

lemma test_products (hu : 0<U) : check U V (WH U V)=atPoint U V Pencil.w*xp U V := by
  have l:=Scheme.identified wEntry U V
  change atPoint U V Pencil.w * atPoint U V Pencil.p=atPoint U V om at l
  rw [om,pv hu,check_defect,products_tab hu] at l
  exact l.symm

lemma entries (i : Label) :
    ray U V i*atPoint U V Pencil.factor=tab U V rays i := by
  rcases labels i with rfl|rfl|rfl|rfl
  · exact Scheme.identified firstEntry U V
  · exact Scheme.identified nextEntry U V
  · exact Scheme.identified thirdEntry U V
  · exact Scheme.identified lastEntry U V

lemma ray_formula (hu : 0<U) (i : Label) :
    ray U V i*atPoint U V Pencil.factor=
      WH U V i*atPoint U V t-W U V i*atPoint U V Pencil.w := by
  rw [entries,←weights_tab hu,←products_tab hu]
  rcases labels i with rfl|rfl|rfl|rfl <;>
    norm_num only [tab,products,rays,Matrix.cons_val,Read.number,Nat.cast_zero,
      Read.neg,Read.sub,Read.mul] <;> ring

lemma mass_ray {m : Label→ℝ} (hu : 0<U) (hv : 0<V) (ready : check U V m=0)
    (h : ∃ r s : ℝ, ∀ i,m i=r*W U V i+s*WH U V i) :
    ∃ α : ℝ, ∀ i, m i=α*ray U V i := by
  obtain ⟨r,s,h⟩:=h
  rw [check_linear h,test_weights hu,test_products hu] at ready
  have d : r*atPoint U V t+s*atPoint U V Pencil.w=0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (steeper hu hv).ne
    linear_combination ready
  have n:=(Read.pos plain_t (Gates.positive hu hv)).ne'
  refine ⟨s*atPoint U V Pencil.factor/atPoint U V t,fun i=>?_⟩
  apply mul_right_cancel₀ n
  rw [mul_right_comm (_/_) (ray U V i),div_mul_cancel₀ _ n,h]
  linear_combination W U V i*d-s*ray_formula hu i

end LinePencil
