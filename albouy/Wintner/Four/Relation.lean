module

public import Four.Partners

/-! Four noncollinear labels have a nonzero dependence. No argument
about the signs of barycentric coordinates is assumed. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F} {x y : V F}
  {a b c : Label → F} {q : Row Label F} {i j k l : Label}

theorem All.extend (h : i ≠ j) : ∃ k l, All i j k l := by
  obtain ⟨r,s,t,u⟩ := All.fill i
  rcases u.cases j with e|rfl|rfl|rfl
  · exact (h e.symm).elim
  · exact ⟨_,_,u⟩
  · exact ⟨_,_,u.mid⟩
  exact ⟨_,_,u.last.mid⟩

theorem Wide.ordered (w : Wide q) :
    ∃ i j k l : Label, All i j k l ∧ ((q j-q i) ⨯₃ (q k-q i)) ≠ 0 := by
  obtain ⟨i,j,k,h⟩ := w
  have a : i ≠ j := by rintro rfl; exact (free_left h) (sub_self _)
  have b : i ≠ k := by rintro rfl; exact h (by rw [sub_self,map_zero])
  have d : j ≠ k := by rintro rfl; exact h (cross_self _)
  obtain ⟨l,hl⟩ := All.complete a b d
  exact ⟨i,j,k,l,hl,h⟩

theorem Chart.relation (t : Chart D q x y a b) (w : Wide q) :
    ∃ c : Label → F, Depend D q c ∧ ∃ l, c l ≠ 0 := by
  obtain ⟨i,j,k,l,h,hn⟩ := w.ordered
  obtain ⟨u,v,chart,s⟩ := t.reframe hn
  let c (r : Label) := if r=i then u l+v l-1 else if r=j then -u l else
                        if r=k then -v l else 1
  have ci : c i = u l+v l-1 := by simp [c]
  have cj : c j = -u l := by simp [c,h.ij.symm]
  have ck : c k = -v l := by simp [c,h.ik.symm,h.jk.symm]
  have cl : c l = 1 := by simp [c,h.il.symm,h.jl.symm,h.kl.symm]
  refine ⟨c,⟨?_,?_,?_⟩,l,by rw [cl];exact one_ne_zero⟩
  · intro r
    rcases h.cases r with e|e|e|e <;> rw [e]
    · rw [ci]
      exact (still D).sub_mem ((still D).add_mem (chart.da l) (chart.db l)) (still D).one_mem
    · rw [cj];exact (still D).neg_mem (chart.da l)
    · rw [ck];exact (still D).neg_mem (chart.db l)
    rw [cl];exact (still D).one_mem
  · rw [h.sum,ci,cj,ck,cl];ring
  · rw [h.sum,ci,cj,ck,cl,show q l = _ from (sub_eq_iff_eq_add).mp (s l)]
    module

theorem Depend.more (g : Depend D q c) (w : Apart q) (h : All i j k l)
    (z : c i = 0) (r : c j ≠ 0) : c k ≠ 0 := by
  intro e
  have a := g.relative l
  rw [h.sum,z,e,zero_smul,zero_smul,sub_self,smul_zero,add_zero,add_zero,zero_add] at a
  exact sub_ne_zero.mpr (w j l h.jl) ((smul_eq_zero.mp a).resolve_left r)

end Four
