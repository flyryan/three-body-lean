import PositionRank

/-! A linear equation in velocities, plus a genuine position equation,
forces a prime of height two to contain any whole velocity line
parallel to that equation through its generic point. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {P : Ideal Phase}

lemma nonnull [CharZero E] (a : V E) :
    ∃ w : V E, a ⋆₃ w=0 ∧ w ⋆₃ w≠0 := by
  by_cases h : a 0=0
  · exact ⟨![1,0,0],by simp [dot3,h]⟩
  let u : V E := ![-a 1,a 0,0]
  let v : V E := ![-a 2,0,a 0]
  have p : a ⋆₃ u=0 := by simp [dot3,u];ring
  have q : a ⋆₃ v=0 := by simp [dot3,v];ring
  by_cases n : u ⋆₃ u=0
  · by_cases t : v ⋆₃ v=0
    · have r : a 1≠0 := by
        intro k
        simp [u,dot3,k,h] at n
      have s : a 2≠0 := by
        intro k
        simp [v,dot3,k,h] at t
      refine ⟨u+v,by rw [dot_add,p,q,add_zero],?_⟩
      rw [add_dot,dot_add,dot_add,n,t,zero_add,add_zero,dot_comm v u,← two_mul]
      exact mul_ne_zero (by norm_num) (by simpa [dot3,u,v] using mul_ne_zero r s)
    · exact ⟨v,q,t⟩
  · exact ⟨u,p,n⟩

def ray (φ : Phase →+* E) (w : V E) : Phase →+* Polynomial E :=
  eval₂Hom (Polynomial.C.comp (φ.comp C)) (fun i =>
    Polynomial.C (φ (X i))+Polynomial.X*Polynomial.C (pack w 0 i))

lemma ray_C (φ : Phase →+* E) (w : V E) (a : domain) :
    ray φ w (C a)=Polynomial.C (φ (C a)) := eval₂Hom_C _ _ _

lemma ray_X (φ : Phase →+* E) (w : V E) (i : Idx) :
    ray φ w (X i)=Polynomial.C (φ (X i))+Polynomial.X*Polynomial.C (pack w 0 i) :=
  eval₂Hom_X' _ _ _

def probe (φ : Phase →+* E) (w : V E) (t : E) : Phase →+* E :=
  (Polynomial.evalRingHom t).comp (ray φ w)

lemma probe_C (φ : Phase →+* E) (w : V E) (t : E) (x : domain) :
    probe φ w t (C x)=φ (C x) := by
  change Polynomial.eval t (ray φ w (C x))=_
  rw [ray_C,Polynomial.eval_C]

lemma probe_X (φ : Phase →+* E) (w : V E) (t : E) (j : Idx) :
    probe φ w t (X j)=φ (X j)+t*pack w 0 j := by
  change Polynomial.eval t (ray φ w (X j))=_
  rw [ray_X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C]

lemma probe_zero (φ : Phase →+* E) (w : V E) : probe φ w 0=φ := by
  apply MvPolynomial.ringHom_ext (probe_C _ _ _)
  intro i
  rw [probe_X,zero_mul,add_zero]

lemma ray_lin (φ : Phase →+* E) (w : V E) (b : Idx → domain)
    (k : φ (lin b)=0) (t : (fun i => φ (C (b (.inl i)))) ⋆₃ w=0) :
    ray φ w (lin b)=0 := by
  have z : (∑ i, φ (C (b i))*pack w 0 i)=0 := by
    rw [Fintype.sum_sum_type]
    simpa [pack,Fin.sum_univ_three,dot3] using t
  calc
    _ = Polynomial.C (φ (lin b))+Polynomial.X*Polynomial.C (∑ i, φ (C (b i))*pack w 0 i) := by
      simp only [lin,map_sum,map_mul,ray_C,ray_X,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [k,z,map_zero,mul_zero,add_zero]

lemma line_contains {φ : Phase →+* E} (ker : ∀ x, φ x=0 ↔ x∈P) (p : P.IsPrime)
    (v : P.height=2) (nh : ¬ Horizontal P) {b : Idx → domain}
    (nz : ∃ i, C (b i)∉P) (w : V E) (k : ray φ w (lin b)=0) :
    P≤RingHom.ker (ray φ w) := by
  let f : Phase →+* Poly E := MvPolynomial.map (φ.comp C)
  let g : Poly E →+* Polynomial E := eval₂Hom Polynomial.C (fun i => ray φ w (X i))
  have comp : g.comp f=ray φ w := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,g,f,map_C,eval₂Hom_C,ray_C]
    · intro i
      simp only [RingHom.comp_apply,g,f,map_X,eval₂Hom_X']
  have ki : (⊥:Ideal Phase)<RingHom.ker f := by
    unfold Horizontal at nh
    push Not at nh
    obtain ⟨a,n,h⟩ := nh
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have u : C a∈RingHom.ker f := by
      rw [RingHom.mem_ker]
      simp only [f,map_C,RingHom.comp_apply,(ker _).mpr h,map_zero]
    rw [e,Ideal.mem_bot] at u
    exact n (by simpa using congrArg (MvPolynomial.eval (0:Idx → domain)) u)
  have kj : RingHom.ker f<RingHom.ker (ray φ w) := by
    apply lt_of_le_not_ge
    · intro x hx
      rw [RingHom.mem_ker] at *
      rw [←comp,RingHom.comp_apply,hx,map_zero]
    · intro e
      have q : f (lin b)=0 := e (show lin b∈RingHom.ker (ray φ w) from k)
      obtain ⟨i,n⟩ := nz
      apply n
      rw [←ker]
      have u := congrArg (MvPolynomial.eval (dvect E i)) q
      cases i <;> simpa [lin,f,dvect] using u
  have kp : RingHom.ker (ray φ w)≤P := by
    intro x hx
    rw [←ker,←probe_zero φ w,probe,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  by_contra no
  have fi := RingHom.ker_isPrime f
  have fj := RingHom.ker_isPrime (ray φ w)
  have ij := Ideal.height_add_one_le_of_lt_of_isPrime ki
  have jk := Ideal.height_add_one_le_of_lt_of_isPrime kj
  have kp' := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge kp no)
  have o := (add_le_add_left ((add_le_add_left ij 1).trans jk) 1).trans kp'
  rw [Ideal.height_bot,v] at o
  norm_num at o
end
end Three.RealPhase.Data
