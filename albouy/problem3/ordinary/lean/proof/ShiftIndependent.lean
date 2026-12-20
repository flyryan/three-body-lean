import ReducedDegree

/-! Powers of the invariant on the other branch are independent.
A sequence of their representatives cannot have bounded degree. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {P F B f : Poly E}

lemma head_add (d : f.totalDegree<B.totalDegree) :
    (B+f).totalDegree=B.totalDegree ∧ headForm (B+f)=headForm B := by
  have t : (-f).totalDegree<B.totalDegree := by rw [totalDegree_neg];exact d
  simpa only [sub_neg_eq_add] using head_sub t

lemma nonvanish_powers (k : Prime P) (a : P∣headForm F) (n : ¬P∣headForm B)
    (h : 0<B.totalDegree) (s : Finset ℕ) (g : ℕ → E) (m : ℕ) (b : m∈s)
    (v : g m≠0) (w : ∀ i∈s, i≤m) : ¬F∣∑ i∈s, C (g i)*B^i := by
  classical
  have z := poly_nz h
  have r : ¬P∣headForm (C (g m)*B^m) := by
    rw [head_mul (C_ne_zero.mpr v) (pow_ne_zero m z),hom_head
      (show Hom 0 (C (g m):Poly E) from isHomogeneous_C _ _) (C_ne_zero.mpr v),head_pow z]
    intro y
    rcases k.dvd_or_dvd y with u|u
    · exact k.not_isUnit (isUnit_of_dvd_unit u ((isUnit_iff_ne_zero.mpr v).map C))
    · exact n (k.dvd_of_dvd_pow u)
  have d : (C (g m)*B^m).totalDegree=B.totalDegree*m := by
    rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr v) (pow_ne_zero m z),totalDegree_C,
      zero_add,exact_pow z]
  intro bad
  by_cases l : m=0
  · have t : s={m} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨b,fun x hx => by have := w x hx;omega⟩
    rw [t,Finset.sum_singleton] at bad
    exact r (dvd_trans a (head_dvd bad (mul_ne_zero (C_ne_zero.mpr v) (pow_ne_zero m z))))
  let q := ∑ i∈s.erase m, C (g i)*B^i
  have j : q.totalDegree<(C (g m)*B^m).totalDegree := by
    rw [d]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left (show m-1<m by omega) h)
    apply totalDegree_finsetSum_le
    intro i t
    obtain ⟨y,t⟩ := Finset.mem_erase.mp t
    have u := w i t
    apply le_trans (totalDegree_mul _ _)
    rw [totalDegree_C,zero_add,exact_pow z]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [←Finset.sum_erase_add _ _ b,add_comm] at bad
  have e := head_add j
  have nz : C (g m)*B^m+q≠0 :=
    poly_nz (by rw [e.1];exact Nat.zero_lt_of_lt j)
  exact r (e.2 ▸ dvd_trans a (head_dvd bad nz))

lemma shift_independent (t : Prime F) (k : Prime P) (a : P∣headForm F)
    (n : ¬P∣headForm B) (h : 0<B.totalDegree) (u : ¬ F∣f)
    (p : ℕ → Poly E) (r : ∀ i, cut F (p i)=cut F (B^i*f)) :
    LinearIndependent E p := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g e i y
  by_contra v
  let V := s.filter (fun j => g j≠0)
  obtain ⟨m,b,w⟩ := Finset.exists_max_image V id ⟨i,Finset.mem_filter.mpr ⟨y,v⟩⟩
  apply nonvanish_powers k a n h V g m b (Finset.mem_filter.mp b).2 w
  apply (t.dvd_or_dvd (b:=f) ?_).resolve_right u
  apply cut_zero.mp
  have j : ∑ i∈V, g i • p i=0 := by
    rw [show (∑ i∈V, g i • p i)=∑ i∈s, g i • p i from
      Finset.sum_subset (Finset.filter_subset _ _) (by
        intro i t z
        have w : g i=0 := by simpa [V,t] using z
        rw [w,zero_smul]),e]
  rw [Finset.sum_mul,map_sum,←map_zero (cut F)]
  have out := congrArg (cut F) j
  rw [map_sum] at out
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) out
  rw [smul_eq_C_mul,map_mul (cut F) (C (g i)) (p i),r,←map_mul,mul_assoc]

theorem unbounded_shifts (t : Prime F) (k : Prime P) (a : P∣headForm F)
    (n : ¬P∣headForm B) (h : 0<B.totalDegree) (u : ¬ F∣f)
    (d : ℕ) (b : ∀ i : ℕ, ∃ p, cut F p=cut F (B^i*f) ∧ p.totalDegree≤d) :
    False := by
  choose q e w using b
  let V := restrictTotalDegree Idx E d
  let z : ℕ → V := fun i => ⟨q i,(mem_restrictTotalDegree _ _ _).mpr (w i)⟩
  have l : LinearIndependent E z := LinearIndependent.of_comp V.subtype
    (shift_independent t k a n h u q e)
  have zf := l.finite
  exact not_finite ℕ
end
end Three
