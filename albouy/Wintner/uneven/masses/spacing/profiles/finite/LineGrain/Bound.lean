module

public import LineGrain.Volume

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

variable {p : LineScale.Params K}

omit [CharZero K] in
lemma Cap.width_bound {m : ℤ} {f : Biv K} (e : Cap m f) {s : ℕ} (v : m≤2*(s:ℤ)) (w : K) :
    (atColumn w f).natDegree ≤ s := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j h
  have a : f.coeff j=0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [e j i (by omega),Polynomial.coeff_zero]
  rw [atColumn,Polynomial.coeff_map,a,map_zero]

omit [CharZero K] in
lemma cap_roots {g : Polynomial K} {m : ℕ} (n : g≠0) (e : g.natDegree≤m) :
    ∃ s : Finset K,s.card≤m ∧ ∀ z,Polynomial.eval z g=0 → z∈s := by
  classical
  exact ⟨g.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' g).trans e),fun _ u=>Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots n).mpr u)⟩

theorem nine (i : I) (h : Data p d) (hp : p.n ≠ 0) (v : Live p) (w : K) :
    ∃ s : Finset K,s.card≤9 ∧ ∀ r,Accepts d r w → r∈s := by
  obtain ⟨n,l,t,e⟩:=at_height i h hp v w
  rw [←along] at e
  have m : atColumn w (screen d n)≠0 := fun s=>e (s ▸ Polynomial.eval_zero)
  obtain ⟨z,o,r⟩:=cap_roots (m:=9) m ((degrees d n).width_bound (by omega) w)
  exact ⟨z,o,fun x a=>r x (by rw [along]; exact a n l t)⟩

theorem covers (i : I) (h : Data p d) (hp : p.n ≠ 0) (v : Live p) (w : K) :
    ∃ s : Finset K,s.card≤9 ∧ ∀ r, r≠0 → ∀ q : Flight I K,
      Base d q r w → vol q=0 → r∈s := by
  obtain ⟨z,l,o⟩:=nine i h hp v w
  exact ⟨z,l,fun r a _ b g=>o r (necessary i b h a g)⟩

#print axioms covers

end

end LineGrain
