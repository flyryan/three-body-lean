import CoreReduction

/-! This isolates the remaining algebraic assertion. No additional
invariance is assumed on a prime of lower height. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry

structure Remaining (m : Data) (c : ℝ) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  height : P.height=2
  stable : m.Invariant P
  level : m.residual c∈P
  free (F : Angles) : m.byAngle F∈P → F=0

variable {m : Data} {P J : Ideal Phase} {h c : ℝ} {ℓ : V ℝ}

theorem reduce_fifth (p : P.IsPrime) (t : P.height=5) (l : ℓ≠0)
    (a : m.joint h ℓ≤P) (st : m.Invariant P) :
    ∃ Q, m.Remaining (h*(ℓ ⋆₃ ℓ)) Q := by
  obtain ⟨J,j,s,k⟩ := lower_prime p (lt_of_le_of_lt (m.joint_count h ℓ)
    (show 4<P.height by rw [t];norm_num)) a
  obtain ⟨U,W,u,b⟩ := drop_all p j l s k.le
  refine ⟨U,u.prime,?_,u.stable st,u.sub b,fun _ v => u.no_angle v⟩
  have d := u.height
  rw [t,show (5:ℕ∞)=2+↑(3:ℕ) by norm_num] at d
  have le : U.height≤2 := (ENat.add_le_add_iff_right (by simp)).mp d
  have i := u.prime
  have j' := u.base
  have bnd := Ideal.height_add_one_le_of_lt_of_isPrime (u.strict k)
  have lo := (add_le_add_left (residual_rank u.base b) (1:ℕ∞)).trans bnd
  rw [show (1:ℕ∞)+1=2 by norm_num] at lo
  exact le_antisymm le lo

theorem reduce_orbits (l : ℓ≠0) (f : m.fifth h ℓ) :
    ∃ Q, m.Remaining (h*(ℓ ⋆₃ ℓ)) Q := by
  obtain ⟨S,a,p,t,e,w,k⟩ := f
  exact reduce_fifth p t l (joint_le.mpr ⟨(fixed_H a).mpr e,(fixed_L a).mpr w⟩)
    (invariant_set a k)

lemma below_or_fifth (p : P.IsPrime) (ht : P.height≤5) (l : ℓ≠0)
    (a : m.joint h ℓ≤P) (st : m.Invariant P) (b : P∉(m.joint h ℓ).minimalPrimes) :
    ∃ Q, m.Remaining (h*(ℓ ⋆₃ ℓ)) Q := by
  have five : 5≤P.height := by
    by_contra! no
    apply b
    refine ⟨⟨p,a⟩,?_⟩
    intro J j k
    by_contra g
    have u := lt_of_le_not_ge k g
    have := j.1
    have t := (add_le_add_left (any_joint_lower j.1 l j.2) (1:ℕ∞)).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime u)
    rw [show (4:ℕ∞)+1=5 by norm_num] at t
    exact no.not_ge t
  exact reduce_fifth p (le_antisymm ht five) l a st

lemma Remaining.square_out (v : m.Remaining c P) : m.S∉P := by
  intro b
  let F : Angles := MvPolynomial.X 0*MvPolynomial.X 0+MvPolynomial.X 1*MvPolynomial.X 1+
      MvPolynomial.X 2*MvPolynomial.X 2
  have z : F=0 := v.free F (by
    simp only [byAngle,F,map_add,map_mul,MvPolynomial.eval₂Hom_X']
    exact b)
  have u := congrArg (MvPolynomial.eval (fun _ => (1:ℝ))) z
  norm_num [F] at u

#print axioms reduce_fifth
#print axioms reduce_orbits
#print axioms below_or_fifth
end
end Three.RealPhase.Data
