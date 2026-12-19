import ConeReduction

/-! Descent of factoriality when the units in the quadratic extension
lie in a field. Conjugate prime pairs give a norm. A fixed prime gives
a nonzero real or imaginary part associated with the prime. -/
namespace Three.PlusI
noncomputable section
open QuadraticAlgebra
variable {R : Type} [CommRing R] {q : PlusI R}

def ScalarUnits (A : Type) [CommRing A] :=
  ∀ u : A, IsUnit u → 1+u≠0 → IsUnit (1+u)

lemma divides_real {a b : R} : inc R a∣inc R b ↔ a∣b :=
  algebraMap_dvd_iff_dvd (a:=(-1:R)) (b:=0)

lemma unit_back {a : R} (u : IsUnit (inc R a)) : IsUnit a := by
  apply isUnit_of_dvd_one
  exact divides_real.mp u.dvd

lemma paired (h : Prime q) (z : ¬q∣star q) (a : R) :
    q∣inc R a ↔ q.norm∣a := by
  rw [←divides_real (R:=R),norm_mul]
  refine ⟨?_,dvd_trans (dvd_mul_right _ _)⟩
  rintro ⟨x,hx⟩
  have t := congrArg star hx
  rw [star_inc,star_mul] at t
  have b : q∣star x*star q := t ▸ (show q∣inc R a from ⟨x,hx⟩)
  obtain ⟨y,e⟩ := (h.dvd_or_dvd b).resolve_right z
  exact ⟨y,by rw [t,e,mul_right_comm]⟩

variable [IsDomain (PlusI R)]

lemma fixed_part (s : ScalarUnits (PlusI R)) (two : IsUnit (2:R))
    (h : q≠0) (z : q∣star q) :
    ∃ a : R, q∣inc R a ∧ inc R a∣q := by
  obtain ⟨x,y⟩ := parts_dvd two z
  by_cases v : q.re=0
  · exact ⟨q.im,y,⟨j R,by simpa [v] using (pieces q).symm⟩⟩
  obtain ⟨u,e⟩ := z
  have w := congrArg star e
  rw [star_star,star_mul,e,mul_left_comm] at w
  have a : IsUnit u := IsUnit.of_mul_eq_one (star u)
    (mul_left_cancel₀ h (by rw [mul_one,mul_comm u];exact w.symm))
  have t : inc R q.re*inc R 2=q*(1+u) := by rw [real_bound,e,mul_add,mul_one]
  have n : 1+u≠0 := by
    intro k
    rw [k,mul_zero] at t
    exact mul_ne_zero ((map_ne_zero_iff _ (injective R)).mpr v) (two.map (inc R)).ne_zero t
  exact ⟨_,x,(s u a n).dvd_mul_right.mp ⟨_,t.symm⟩⟩

lemma contract (s : ScalarUnits (PlusI R)) (two : IsUnit (2:R)) (h : Prime q) :
    ∃ a : R, ¬IsUnit a ∧ ∀ b, q∣inc R b ↔ a∣b := by
  have nonunit (a : R) (e : q∣inc R a) : ¬IsUnit a :=
    fun u => h.not_isUnit (isUnit_of_dvd_unit e (u.map (inc R)))
  by_cases z : q∣star q
  · obtain ⟨a,b,c⟩ := fixed_part s two h.ne_zero z
    exact ⟨_,nonunit a b,fun r => by rw [←divides_real (R:=R)];exact ⟨dvd_trans c,dvd_trans b⟩⟩
  · exact ⟨_,nonunit q.norm ((paired h z _).mpr (dvd_refl _)),paired h z⟩

variable [IsDomain R]

omit [IsDomain (PlusI R)] in
theorem descend_factorial [WfDvdMonoid R] (u : UniqueFactorizationMonoid (PlusI R))
    (s : ScalarUnits (PlusI R)) (two : IsUnit (2:R)) : UniqueFactorizationMonoid R := by
  have _i : IsDomain (PlusI R) := IsDomain.mk
  refine UniqueFactorizationMonoid.mk (fun {p} => ⟨?_,Prime.irreducible⟩)
  intro v
  obtain ⟨q,h,r⟩ := WfDvdMonoid.exists_irreducible_factor
    (show ¬IsUnit (inc R p) from fun a => v.not_isUnit (unit_back a))
    ((map_ne_zero_iff _ (injective R)).mpr v.ne_zero)
  have b := UniqueFactorizationMonoid.irreducible_iff_prime.mp h
  obtain ⟨a,k,t⟩ := contract s two b
  have m := (v.dvd_iff.mp ((t p).mp r)).resolve_left k
  refine ⟨v.ne_zero,v.not_isUnit,?_⟩
  intro x y z
  have j := dvd_trans r (map_dvd (inc R) z)
  rw [map_mul] at j
  exact (b.dvd_or_dvd j).imp (fun g => dvd_trans m.dvd_dvd.1 ((t _).mp g))
    (fun g => dvd_trans m.dvd_dvd.1 ((t _).mp g))

#print axioms descend_factorial
end
end Three.PlusI
