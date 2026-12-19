import DistanceFree

/-! At any energy and nonzero angular vector, a preserved family of
codimension at most five with prime vanishing ideal has algebraically
independent mutual distances. No arithmetic restriction occurs here. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

lemma realize_triangle {s : Edge → ℝ} (t : ∀ i, s i∈Set.Ioo (1:ℝ) 2) :
    ∃ q, Apart q ∧ dist q=s := by
  let a := s .x
  let b := s .y
  let c := s .z
  obtain ⟨ax,bx⟩ : 1<a ∧ a<2 := t .x
  obtain ⟨ay,by'⟩ : 1<b ∧ b<2 := t .y
  obtain ⟨az,bz⟩ : 1<c ∧ c<2 := t .z
  have na : 0<a := by linarith
  have nb : 0<b := by linarith
  have nc : 0<c := by linarith
  let d := (c^2-a^2-b^2)/(2*a)
  have eq : d*(2*a)=c^2-a^2-b^2 := div_mul_cancel₀ _ (mul_pos zero_lt_two na).ne'
  have q : -b<d := by
    apply lt_of_mul_lt_mul_right _ (mul_pos zero_lt_two na).le
    rw [eq]
    linarith only [mul_pos (show 0<c-a+b by linarith) (show 0<c+a-b by linarith)]
  have r : d<b := by
    apply lt_of_mul_lt_mul_right _ (mul_pos zero_lt_two na).le
    rw [eq]
    linarith only [mul_pos (show 0<a+b-c by linarith) (show 0<a+b+c by linarith)]
  have w : 0≤b^2-d^2 := by linarith only [mul_pos (sub_pos.mpr r) (show 0<b+d by linarith)]
  let u := Real.sqrt (b^2-d^2)
  have hu : u^2=b^2-d^2 := Real.sq_sqrt w
  let x : V ℝ := ![a,0,0]
  let y : V ℝ := ![d,u,0]
  let p := pack x y
  have xp : edgeAt p .x=x := funext fun i => at_x p i
  have yp : edgeAt p .y=y := funext fun i => at_y p i
  have e : dist p=s := by
    funext i
    rw [dist]
    cases i with
    | x =>
      rw [xp,show x ⋆₃ x=a^2 by simp [x,dot3,pow_two],Real.sqrt_sq na.le]
    | y =>
      have v : y ⋆₃ y=b^2 := by simp [y,dot3];linarith only [hu]
      rw [yp,v,Real.sqrt_sq nb.le]
    | z =>
      have v : (x+y) ⋆₃ (x+y)=c^2 := by
        simp [x,y,dot3]
        linarith only [hu,eq]
      rw [at_z,xp,yp,v,Real.sqrt_sq nc.le]
  exact ⟨p,fun i => by rw [e];exact (zero_lt_one.trans (t i).1).ne',e⟩

lemma side_injective {F : SidePoly} (e : sideIn F=0) : F=0 := by
  apply MvPolynomial.funext_set (fun _ => Set.Ioo (1:ℝ) 2) (fun _ =>
    Set.Ioo_infinite (by norm_num))
  intro s hs
  obtain ⟨q,a,t⟩ := realize_triangle (fun i => hs i (Set.mem_univ _))
  rw [←t,←eval_sides a,e,map_zero,map_zero]

variable {m : Data} {P : Ideal Phase} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem no_side_equation (p : P.IsPrime) (ht : P.height≤5) (l : ℓ≠0)
    (a : m.joint h ℓ≤P) (st : m.Invariant P) {F : SidePoly} (u : sideMap F∈P) : F=0 := by
  apply side_injective
  apply rotation_free p ht l a st
  · rw [←side_eq];exact m.side_fixed _
  · rw [←side_eq];exact u

lemma read_sides {r : Snapshot} (ok : m.Valid r) (F : SidePoly) :
    observe (relative r) (sideMap F)=eval (dist r.1.pair) F := by
  change sample r.1.pair r.2.pair _=_
  have a := r.1.admissible.mpr ok.1
  rw [sample_eq a,side_eq,at_C,eval_sides]

theorem distances_free (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height≤5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (st : m.Persists S)
    (F : SidePoly) (eq : ∀ r∈S, eval (dist r.1.pair) F=0) : F=0 := by
  apply no_side_equation p ht l
    (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩) (invariant_set a st)
  rintro _ ⟨r,w,rfl⟩
  rw [read_sides (a r w),eq r w]

theorem side_witness (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height≤5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (st : m.Persists S) (F : SidePoly) (n : F≠0) :
    ∃ r∈S, eval (dist r.1.pair) F≠0 := by
  by_contra! bad
  exact n (distances_free a p ht onH onL l st F bad)

#print axioms no_side_equation
#print axioms distances_free
#print axioms side_witness
end
end Three.RealPhase.Data
