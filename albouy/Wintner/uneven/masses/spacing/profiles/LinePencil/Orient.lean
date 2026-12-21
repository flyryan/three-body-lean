module

public import LinePencil.Physical

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ μ : ℝ}

lemma reverse (a : Alignment u b o x y z α β γ) : Alignment u b o (-x) y (-z) α (-β) γ := by
  have d (u : Row Label ℝ) (x : V ℝ) : axis u o (-x)= -(axis u o x) := by
    funext i
    simp only [axis,dotProduct_neg,Pi.neg_apply]
  obtain ⟨l,r,p,w,s⟩:=a
  refine ⟨?_,?_,p,?_,?_⟩
  · intro i j
    rw [l i j]
    simp only [Beam.angle,dotProduct_neg,show ∀ w z : ℝ, -w- -z= -(w-z) by intros;ring,neg_smul,smul_neg,neg_neg]
  · refine ⟨?_,r.fn,?_,?_,?_,?_,?_⟩ <;>
      simp [r.en,r.nn,r.ef,r.ne,r.nf,r.orient]
  · rw [d,d,w,smul_neg]
  · intro i j
    rw [d,d]
    simp only [Pi.neg_apply]
    linear_combination -s i j

lemma order (a : Alignment u b o x y z α β γ) (h : Apart u) :
    ∃ (x₀ z₀ : V ℝ) (β₀ : ℝ) (σ : Equiv.Perm Label), (β₀=β ∨ β₀= -β) ∧
      Alignment u b o x₀ y z₀ α β₀ γ ∧ StrictMono (axis u o x₀ ∘ σ) ∧
      axis u o x₀ (σ 1)-axis u o x₀ (σ 0) ≤ axis u o x₀ (σ 3)-axis u o x₀ (σ 2) := by
  obtain ⟨σ,d⟩:=LinePack.arrange (axis u o x) (axial_axis a.line h o)
  rcases le_total (axis u o x (σ 1)-axis u o x (σ 0)) (axis u o x (σ 3)-axis u o x (σ 2)) with k|k
  · exact ⟨x,z,β,σ,.inl rfl,a,d,k⟩
  refine ⟨-x,-z,-β,EqualStep.flip.trans σ,.inr rfl,reverse a,?_,?_⟩
  · intro i j lt
    simp only [Function.comp_apply,Equiv.trans_apply,axis,dotProduct_neg,neg_lt_neg_iff]
    exact d (Fin.rev_lt_rev.mpr lt)
  · change axis u o (-x) (σ 2)-axis u o (-x) (σ 3) ≤ axis u o (-x) (σ 0)-axis u o (-x) (σ 1)
    simp only [axis,dotProduct_neg] at k ⊢
    linarith only [k]

lemma small_regular (a : β≠0) (b : 4*β^2≠1) : Regular 3 β := by
  obtain ⟨c,d,_⟩:=first_four β
  intro i hi
  change front β i≠0
  have t : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases t with rfl|rfl|rfl
  · rw [first_front]; exact one_ne_zero
  · rw [c];exact mul_ne_zero (by norm_num) a
  rw [d];exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr b)

end LinePencil
