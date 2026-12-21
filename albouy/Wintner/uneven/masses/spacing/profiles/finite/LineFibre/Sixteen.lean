module

public import LinePairs.Count

/-! Degree bounds on the two graphs of allowed scale parameters. -/
@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset Polynomial
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

private lemma curve_bound (i : I) (h : Data p d) (a : Admissible p)
    {f : K[X]} {b : K} {t : ℕ} (hb : b≠0)
    (rows : ∀ r w, Accepts d r w → eval r f + b*w=0)
    (bound : ∀ n : ℕ, n ≤ 23 → ∀ j : ℕ, j < 10 →
       ((screen d n).coeff j).natDegree * f.natDegree + j ≤ t) : Bound d t := by
  classical
  let q := C (-(b⁻¹))*f
  have small : q.natDegree≤f.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add])
  have y (r w : K) (e : Accepts d r w) : w=eval r q := by
    dsimp only [q]
    rw [eval_mul,eval_C]
    have s:=rows r w e
    apply mul_left_cancel₀ hb
    rw [←mul_assoc,mul_neg,mul_inv_cancel₀ hb,neg_mul,one_mul,←add_eq_zero_iff_eq_neg]
    rwa [add_comm]
  obtain ⟨n,l,g,c⟩ := at_height i h a.nonzero a.live (eval 0 q)
  have u : Cap 18 (screen d n) := (degrees d n).raise (by omega)
  have cut : (chart (screen d n) q).natDegree≤t := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    have z := mem_range.mp hj
    exact natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_comp_le.trans (Nat.mul_le_mul_left _ small)) (natDegree_X_pow_le _)).trans
      (bound n g j z))
  rw [←along_chart u] at c
  have ne : chart (screen d n) q≠0 := by
    intro z
    rw [z,eval_zero] at c
    exact c rfl
  obtain ⟨s,t₁,r⟩:=cap_roots ne cut
  refine ⟨s.image (fun z=>(z,eval z q)),card_image_le.trans t₁,?_⟩
  intro x w e
  have k:=y x w e
  subst w
  exact mem_image.mpr ⟨x,r x (by rw [along_chart u];exact e n l g),rfl⟩

private lemma cap9 (d : Table I K) {n j : ℕ} (l : n ≤ 23) (t : j < 10) :
    ((screen d n).coeff j).natDegree ≤ 9-j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k w
  exact degrees d n j k (by omega)

theorem nine (i : I) (h : Data p d) (a : Admissible p) (g : high8 p≠0) :
    Bound d 9 := by
  have small : Cap 2 (screen d 8) := by
    intro i j t
    exact degrees d 8 i j (by omega)
  have m : (foot (screen d 8)).natDegree ≤ 1 := small.width_bound (by decide) 0
  refine curve_bound i h a (f:=foot (screen d 8)) g ?_ ?_
  · intro r w e
    rw [←at8 i h]
    exact e 8 (by decide) (by decide)
  intro n l j t
  exact (Nat.add_le_add (Nat.mul_le_mul (cap9 d l t) m) (le_refl j)).trans
    (by rw [mul_one];omega)

/-- The terms of degree 17 and 18 after a possibly quadratic substitution
are the two upper left entries of the last odd row. Both are zero here. -/
private lemma special (h : Data p d) (z : evenMoment d 2=0) (n : ℕ) (l : n ≤ 23)
    (j : ℕ) (t : j<2) : ((screen d n).coeff j).natDegree≤8-j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k r
  by_cases a : (n:ℤ)-5 < 2*((j:ℤ)+k)
  · exact degrees d n j k a
  obtain rfl : n=23 := by omega
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · obtain rfl : k=9 := by omega
    exact lower h 9
  obtain rfl : k=8 := by omega
  exact (slope d 8).trans (by rw [z,mul_zero])

private lemma quadratic (i : I) (h : Data p d) (a : Admissible p)
    (z : evenMoment d 2=0) (g : high9 p≠0) (x : p.a=0) (y : p.d=0) :
    Bound d 16 := by
  have D:=bound9 d
  refine curve_bound i h a (f:=foot (screen d 9)) g ?_ ?_
  · intro r w e
    rw [←at9 i h x y z]
    exact e 9 (by decide) (by decide)
  intro n l j t
  by_cases m : j<2
  · exact (Nat.add_le_add (Nat.mul_le_mul (special h z n l j m) D) (le_refl j)).trans (by omega)
  exact (Nat.add_le_add (Nat.mul_le_mul (cap9 d l t) D) (le_refl j)).trans (by omega)

private theorem short (i : I) (h : Data p d) (r : Admissible p)
    (a : p.a=0) (l : p.d=0) (z : evenMoment d 2=0)
    (g : high8 p=0) (q : high9 p=0) : Bound d 6 := by
  have v := (r.physical a l).1
  by_cases b : low7 p=0
  · by_cases w : low8 p=0
    · have c : (foot (screen d 9)).coeff 0≠0 := by
        rw [intercept]
        change (atZero d 9).coeff 0≠0
        rw [(ninth i h a l).1]
        exact fun e=>impossible r a l b w e q
      refine weaken (across i h v a l _ (bound9 d) c ?_) (by decide)
      intro x y e
      have f:=e 9 (by decide) (by decide)
      rwa [at9 i h a l z,q,zero_mul,add_zero] at f
    have c : (foot (screen d 8)).coeff 0≠0 := by
      rw [intercept]
      change (atZero d 8).coeff 0≠0
      rwa [(eight i h).1]
    refine weaken (across i h v a l _ (bound8 d) c ?_) (by decide)
    intro x y e
    have f:=e 8 (by decide) (by decide)
    rwa [at8 i h,g,zero_mul,add_zero] at f
  refine ⟨∅,by simp,?_⟩
  intro x y e
  have f:=e 7 (by decide) (by decide)
  rw [at7 i h a l,z,mul_zero,zero_div,sub_zero] at f
  exact (b f).elim

/-- At most sixteen ordered pairs satisfy all tests through row 23. -/
theorem sixteen (i : I) (h : Data p d) (r : Admissible p) : Bound d 16 := by
  by_cases f : low6 p=0
  · by_cases g : high8 p=0
    · obtain ⟨a,l⟩:=forced f g
      by_cases z : evenMoment d 2=0
      · by_cases q : high9 p=0
        · exact weaken (short i h r a l z g q) (by decide)
        exact quadratic i h r z q a l
      exact weaken (one_width i h (r.physical a l).1 a l z) (by decide)
    exact weaken (nine i h r g) (by decide)
  refine ⟨∅,by simp,fun x y e => ?_⟩
  exact (f ((at6 i h x y).symm.trans (e 6 (by decide) (by decide)))).elim

/-- The count applies to the scale pairs of all planar normalized series,
regardless of the choice of either sign for the two underlying lengths. -/
theorem sixteen_scales (i : I) (h : Data p d) (a : Admissible p) :
    ∃ s : Finset (K × K), s.card ≤ 16 ∧
      ∀ r w, r≠0 → ∀ q : Flight I K, Base d q r w → vol q=0 → (r,w)∈s := by
  obtain ⟨s,t,u⟩:=sixteen i h a
  exact ⟨s,t,fun r w n _ e f=>u r w (necessary i e h n f)⟩

#print axioms nine
#print axioms sixteen
#print axioms sixteen_scales

end

end LinePairs
