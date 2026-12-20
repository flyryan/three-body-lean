import DistanceResult

/-! A localization criterion for transferring unique factorization.
The clearing factor may be a prime times a unit in the target. -/
namespace Three
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B]

structure OnePrime (f : A →+* B) (a : A) (s : B) : Prop where
  inj : Function.Injective f
  prime : Prime s
  assoc : Associated s (f a)
  clear (x : B) : ∃ n : ℕ, ∃ r : A, f r=f a^n*x

namespace OnePrime
variable {f : A →+* B} {a : A} {s p y z : B}

def Outside (s p : B) : Prop := ∀ n : ℕ, ¬p ∣ s^n

lemma outside [IsDomain B] (d : Prime s) (h : Irreducible p) (u : ¬s∣p) : Outside s p := by
  rintro n ⟨b,e⟩
  obtain ⟨k,rfl⟩ := d.pow_dvd_of_dvd_mul_left n u (show s^n∣p*b by rw [←e])
  have t : p*k=1 := by
    apply mul_left_cancel₀ (pow_ne_zero n d.ne_zero)
    linear_combination -e
  exact h.not_isUnit (IsUnit.of_mul_eq_one k t)

lemma Outside.factor (v : Outside s (y*z)) : Outside s y ∨ Outside s z := by
  by_contra! h
  obtain ⟨i,hi⟩ := not_forall.mp h.1
  obtain ⟨j,hj⟩ := not_forall.mp h.2
  exact v (i+j) (by rw [pow_add];exact mul_dvd_mul (not_not.mp hi) (not_not.mp hj))

lemma take_factor [IsDomain B] (d : Prime s) (h : Irreducible p)
    (n : ℕ) (v : Outside s y) (t : y∣s^n*p) : p∣y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero,one_mul] at t
    obtain ⟨z,e⟩ := t
    have a := (h.isUnit_or_isUnit e).resolve_left (fun g => v 0 g.dvd)
    exact a.dvd_mul_right.mp (show p∣y*z by rw [←e])
  | succ n ih =>
    obtain ⟨z,e⟩ := t
    rw [pow_succ',mul_assoc] at e
    rcases d.dvd_or_dvd (show s∣y*z from ⟨_,e.symm⟩) with ⟨c,rfl⟩|⟨c,rfl⟩
    · have u : Outside s c := fun i r => v (i+1) (by rw [pow_succ'];exact mul_dvd_mul_left _ r)
      rw [mul_assoc] at e
      exact dvd_mul_of_dvd_right (ih u ⟨z,mul_left_cancel₀ d.ne_zero e⟩) _
    · rw [mul_left_comm y] at e
      exact ih v ⟨c,mul_left_cancel₀ d.ne_zero e⟩

variable (l : OnePrime f a s)
include l

omit l in
lemma choose [UniqueFactorizationMonoid A] {t : A} (nt : t≠0) (n : Outside s (f t)) :
    ∃ q, Prime q ∧ q∣t ∧ Outside s (f q) := by
  induction t using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    exact False.elim (nt rfl)
  | h₂ x h => exact False.elim (n 0 (h.map f).dvd)
  | h₃ x q nx r ih =>
    rw [map_mul] at n
    rcases n.factor with h|h
    · exact ⟨q,r,dvd_mul_right _ _,h⟩
    · obtain ⟨u,b,z,y⟩ := ih nx h
      exact ⟨u,b,dvd_mul_of_dvd_right z _,y⟩

lemma pull {q r : A} (u : Prime q) (t : ¬q∣a) (v : f q∣f r) : q∣r := by
  obtain ⟨x,e⟩ := v
  obtain ⟨n,y,h⟩ := l.clear x
  have j : q∣a^n*r := by
    refine ⟨y,l.inj ?_⟩
    rw [map_mul,map_pow,e,map_mul,h,mul_left_comm]
  exact (u.dvd_or_dvd j).resolve_left (fun k => t (u.dvd_of_dvd_pow k))

variable [IsDomain B]

lemma clear_back (x : B) (t : ¬s∣p) {n : ℕ} (u : p∣f a^n*x) : p∣x := by
  have k : p∣s^n*x := dvd_trans u (mul_dvd_mul_right (pow_dvd_pow_of_dvd l.assoc.dvd_dvd.2 _) _)
  obtain ⟨z,e⟩ := k
  obtain ⟨y,hy⟩ := l.prime.pow_dvd_of_dvd_mul_left n t (show s^n∣p*z by rw [←e];exact dvd_mul_right _ _)
  exact ⟨y,mul_left_cancel₀ (pow_ne_zero n l.prime.ne_zero) (by rw [e,hy,mul_left_comm])⟩

theorem lift_prime [UniqueFactorizationMonoid A] (h : Irreducible p) : Prime p := by
  by_cases u : s∣p
  · exact (l.prime.irreducible.associated_of_dvd h u).prime l.prime
  obtain ⟨n,r,e⟩ := l.clear p
  have v := outside l.prime h u
  have z : Outside s (f r) := fun i m => v i (dvd_trans (show p∣f r by rw [e];exact dvd_mul_left _ _) m)
  have j : r≠0 := by
    intro k
    rw [k,map_zero] at e
    exact mul_ne_zero (pow_ne_zero n (l.assoc.prime l.prime).ne_zero) h.ne_zero e.symm
  obtain ⟨q,w,b,o⟩ := choose j z
  have a0 : ¬q∣a := by
    intro k
    exact o 1 (by rw [pow_one];exact dvd_trans (map_dvd f k) l.assoc.dvd_dvd.2)
  have d : f q∣s^n*p :=
    dvd_trans (map_dvd f b) (by rw [e];exact mul_dvd_mul_right (pow_dvd_pow_of_dvd l.assoc.dvd_dvd.2 _) _)
  have pd := take_factor l.prime h n o d
  refine ⟨h.ne_zero,h.not_isUnit,?_⟩
  intro x y g
  obtain ⟨i,c,ec⟩ := l.clear x
  obtain ⟨k,m,em⟩ := l.clear y
  have t : q∣a^n*(c*m) := by
    apply l.pull w a0
    rw [map_mul,map_pow,map_mul,ec,em]
    have qq : f q∣f a^n*p := by rw [←e];exact map_dvd f b
    refine dvd_trans qq (mul_dvd_mul_left _ ?_)
    rw [mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right g _
  rcases (w.dvd_or_dvd ((w.dvd_or_dvd t).resolve_left
    (fun z => a0 (w.dvd_of_dvd_pow z)))) with lq|rq
  · exact Or.inl (l.clear_back x u (ec ▸ dvd_trans pd (map_dvd f lq)))
  · exact Or.inr (l.clear_back y u (em ▸ dvd_trans pd (map_dvd f rq)))

theorem ufd [UniqueFactorizationMonoid A] [WfDvdMonoid B] :
    UniqueFactorizationMonoid B :=
  UniqueFactorizationMonoid.mk (fun {_} => ⟨l.lift_prime,Prime.irreducible⟩)

end OnePrime
end
end Three
