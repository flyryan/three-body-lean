module

public import Ridge.Bridge

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


lemma Chart.cross (f : Chart X Y Z) (p : Peak X Y Z r s) (z : ∀ k,Y k≠0) (k : ι) :
    ∃ i j, Bridge X Y Z r s i j ∧ layer X Z r i=layer X Z r k := by
  let K := layer X Z r
  let D := univ.filter (fun i => K i=K k)
  have e (i) : i∈D ↔ K i=K k := by simp [D]
  obtain ⟨o,t,u⟩ := p.chosen
  obtain ⟨a,l,v⟩ := D.exists_min_image Y ⟨k,(e _).mpr rfl⟩
  have h : Y a<0 := by
    obtain ⟨b,q,y⟩ := f.seek u a (z a)
    have g := v b ((e b).mpr (q.constant.symm.trans ((e a).mp l)))
    exact lt_of_not_ge fun w => y.not_ge (mul_nonneg w (sub_nonneg.mpr g))
  obtain ⟨i,b,w⟩ := (D.filter fun i => Y i<0).exists_max_image Y ⟨a,mem_filter.mpr ⟨l,h⟩⟩
  obtain ⟨d,n⟩ := mem_filter.mp b
  have g := (e i).mp d
  obtain ⟨j,c,y⟩ := f.seek u i (z i)
  refine ⟨i,j,⟨c,n,?_⟩,g⟩
  rcases (z j).lt_or_gt with jn|sj
  · have t := w j (mem_filter.mpr ⟨(e _).mpr (c.constant.symm.trans g),jn⟩)
    exact False.elim (y.not_ge (mul_nonneg_of_nonpos_of_nonpos n.le (sub_nonpos.mpr t)))
  exact sj

omit [Fintype ι] in
lemma Chart.two (f : Chart X Y Z) (r : ℝ) :
    ∃ a c, layer X Z r a ≠ layer X Z r c := by
  obtain ⟨a,c,p⟩ := f.free r
  exact ⟨a,c,fun e => p (by unfold layer at e; linear_combination e)⟩

end Ridge
