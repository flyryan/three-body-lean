import SplitQuotient

/-! A prime divisor in a ring R that becomes factorial after adjoining
i has a nonzero element whose derivative is its own multiple. The
proof only needs the norm, minimality, and the product rule. -/
namespace Three.PlusI
noncomputable section
open QuadraticAlgebra

variable {R : Type} [CommRing R] {P : Ideal R} {D : R → R}

lemma jj_unit (R : Type) [CommRing R] : IsUnit (j R) :=
  IsUnit.of_mul_eq_one (-j R) (by rw [mul_neg,jj,neg_neg])

lemma real_bound (q : PlusI R) : inc R q.re * inc R 2=q+star q := by
  ext <;> simp [re_star,im_star];ring

lemma imag_bound (q : PlusI R) : inc R q.im * inc R 2 * j R=q-star q := by
  ext <;> simp [re_star,im_star];ring

lemma parts_dvd (two : IsUnit (2:R)) {q : PlusI R} (k : q∣star q) :
    q∣inc R q.re ∧ q∣inc R q.im := by
  have t := two.map (inc R)
  refine ⟨t.dvd_mul_right.mp ?_,t.dvd_mul_right.mp ((jj_unit R).dvd_mul_right.mp ?_)⟩
  · rw [real_bound];exact dvd_add (dvd_refl _) k
  · rw [imag_bound];exact dvd_sub (dvd_refl _) k

def twice (D : R → R) (x : PlusI R) : PlusI R := ⟨D x.re,D x.im⟩

lemma twice_law (d : Law D) : Law (twice D) := by
  constructor
  · intro x y
    ext <;> simp [twice,d.add]
  · intro x y
    change twice D (x*y)=twice D x*y+x*twice D y
    ext <;> simp [twice,d.add,prodD d,d.neg] <;> ring

lemma twice_inc (d : Law D) (r : R) : twice D (inc R r)=inc R (D r) := by
  ext <;> simp [twice,d.zero]

lemma twice_star (d : Law D) (q : PlusI R) : twice D (star q)=star (twice D q) := by
  ext <;> simp [twice,d.neg,re_star,im_star]

lemma D_norm (d : Law D) (q : PlusI R) :
    inc R (D q.norm)=twice D q*star q+q*star (twice D q) := by
  rw [←twice_inc d,norm_mul,prodD (twice_law d),twice_star d]

lemma stable_norm (d : Law D) (two : IsUnit (2:R)) (q : PlusI R) (p : Prime q)
    (t : ∀ u, q∣inc R u → q∣inc R (D u)) : q.norm ∣ D q.norm := by
  have h : q∣twice D q := by
    by_cases v : q∣star q
    · obtain ⟨a,b⟩ := parts_dvd two v
      have r : twice D q=inc R (D q.re)+inc R (D q.im)*j R := (pieces (twice D q)).symm
      rw [r]
      exact dvd_add (t _ a) (dvd_mul_of_dvd_left (t _ b) _)
    · have y := t q.norm (by rw [norm_mul];exact dvd_mul_right _ _)
      rw [D_norm d] at y
      have m : q∣twice D q*star q := by
        simpa using dvd_sub y (dvd_mul_right q (star (twice D q)))
      exact (p.dvd_or_dvd m).resolve_right v
  obtain ⟨a,e⟩ := h
  apply (algebraMap_dvd_iff_dvd (a:=(-1:R)) (b:=0)).mp
  change inc R q.norm ∣ inc R (D q.norm)
  refine ⟨a+star a,?_⟩
  rw [D_norm d,norm_mul,e,star_mul];ring

variable [IsDomain (PlusI R)]

lemma captured (v : Divisor P) {q : PlusI R} (h : Prime q) (n : q.norm∈P) (x : R) :
    q∣inc R x ↔ x∈P := by
  let I := Ideal.span {q}
  let J := I.comap (inc R)
  have i : I.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  have j : J.IsPrime := Ideal.comap_isPrime _ _
  have b (t) : t∈J ↔ q∣inc R t := Ideal.mem_span_singleton
  have le : J≤P := by
    intro t k
    obtain ⟨z,w⟩ := (b t).mp k
    have f := congrArg QuadraticAlgebra.norm w
    rw [norm_real,map_mul,pow_two] at f
    have u : t*t∈P := by rw [f];exact P.mul_mem_right _ n
    exact (v.prime.mem_or_mem u).elim id id
  have y : q.norm∈J := (b _).mpr (by rw [norm_mul];exact dvd_mul_right _ _)
  exact ⟨fun a => le ((b _).mpr a),fun a =>
    (b _).mp (v.minimal _ j ⟨_,y,norm_ne_zero h.ne_zero⟩ le a)⟩

omit [IsDomain (PlusI R)] in
lemma selected [UniqueFactorizationMonoid (PlusI R)] (v : P.IsPrime)
    (z : PlusI R) (k : z≠0) (n : z.norm∈P) :
    ∃ q : PlusI R, Prime q ∧ q.norm∈P := by
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (k rfl)
  | h₂ x t => exact False.elim (v.ne_top (P.eq_top_of_isUnit_mem n (t.map QuadraticAlgebra.norm)))
  | h₃ x q u p ih =>
    rw [map_mul] at n
    exact (v.mem_or_mem n).elim (fun e => ⟨_,p,e⟩) (ih u)

theorem darboux [UniqueFactorizationMonoid (PlusI R)] (v : Divisor P)
    (d : Law D) (st : Maintains D P) (two : IsUnit (2:R)) :
    ∃ r∈P, r≠0 ∧ r∣D r := by
  obtain ⟨x,t,k⟩ := v.nz
  have n : (inc R x).norm∈P := by rw [norm_real,pow_two];exact P.mul_mem_left _ t
  obtain ⟨q,h,b⟩ := selected v.prime _ ((map_ne_zero_iff _ (injective R)).mpr k) n
  exact ⟨_,b,norm_ne_zero h.ne_zero,stable_norm d two q h
    (fun r y => (captured v h b _).mpr (st r ((captured v h b _).mp y)))⟩
#print axioms darboux
end
end Three.PlusI
