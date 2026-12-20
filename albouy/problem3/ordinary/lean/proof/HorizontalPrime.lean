import NoPosition

/-! Extend a horizontal prime to the generic position field without
assuming dimension formulae for localizations. -/
namespace Three
noncomputable section
open MvPolynomial

variable {F : Type*} [Field F] {B : Subring F}
    {I : Ideal (Poly B)} {Q J : Ideal (Poly F)}

def reach (cl : Clears B) (I : Ideal (Poly B)) : Ideal (Poly F) where
  carrier := {f | ∃ (a:B) (p:Poly B), p∈I ∧ a≠0 ∧ embed B p=C (a:F)*f}
  zero_mem' := ⟨1,0,I.zero_mem,one_ne_zero,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro f g ⟨a,p,hp,n,e⟩ ⟨b,q,hq,k,u⟩
    refine ⟨a*b,C b*p+C a*q,I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq),
      mul_ne_zero n k,?_⟩
    rw [map_add,map_mul,map_mul,e,u,show embed B (C a)=C (a:F) from map_C _ _,
      show embed B (C b)=C (b:F) from map_C _ _,Subring.coe_mul,map_mul]
    ring
  smul_mem' := by
    rintro g f ⟨a,p,hp,n,e⟩
    obtain ⟨b,q,k,u⟩ := cl g
    refine ⟨b*a,q*p,I.mul_mem_left _ hp,mul_ne_zero k n,?_⟩
    rw [smul_eq_mul,map_mul,e,u,Subring.coe_mul,map_mul]
    ring

variable {cl : Clears B} {f g : Poly F} {p : Poly B} {a : B}

lemma reach_in (cl : Clears B) (h : p∈I) : embed B p∈reach cl I :=
  ⟨1,p,h,one_ne_zero,by rw [Subring.coe_one,map_one,one_mul]⟩

lemma clear_iff (t : I.IsPrime) (h : Horizontal I) (n : a≠0)
    (e : embed B p=C (a:F)*f) : f∈reach cl I ↔ p∈I := by
  constructor
  · rintro ⟨b,q,hq,k,u⟩
    have eq : C b*p=C a*q := by
      apply embed_inj B
      rw [map_mul,map_mul,e,u,show embed B (C a)=C (a:F) from map_C _ _,
        show embed B (C b)=C (b:F) from map_C _ _]
      ring
    exact (t.mem_or_mem (show C b*p∈I by rw [eq];exact I.mul_mem_left _ hq)).resolve_left
      (h b k)
  · exact fun r => ⟨a,p,r,n,e⟩

lemma reach_iff (cl : Clears B) (t : I.IsPrime) (h : Horizontal I) :
    embed B p∈reach cl I ↔ p∈I :=
  clear_iff t h one_ne_zero (by rw [Subring.coe_one,map_one,one_mul])

lemma reach_prime (cl : Clears B) (t : I.IsPrime) (h : Horizontal I) :
    (reach cl I).IsPrime := by
  constructor
  · apply (Ideal.ne_top_iff_one _).mpr
    intro z
    exact (Ideal.ne_top_iff_one _).mp t.ne_top
      ((reach_iff cl t h).mp (by rw [map_one];exact z))
  intro f g fg
  obtain ⟨a,p,n,e⟩ := cl f
  obtain ⟨b,q,k,u⟩ := cl g
  rw [clear_iff t h n e,clear_iff t h k u]
  exact t.mem_or_mem ((clear_iff t h (mul_ne_zero n k)
    (show embed B (p*q)=C ((a*b:B):F)*(f*g) by
      rw [map_mul,e,u,Subring.coe_mul,map_mul];ring)).mp fg)

lemma clear_unit {c : B} (n : c≠0) : IsUnit (C (c:F):Poly F) :=
  (isUnit_iff_ne_zero.mpr (show (c:F)≠0 from fun e => n (Subtype.ext e))).map C

lemma clear_down (p : Q.IsPrime) (n : a≠0) (e : C (a:F)*f∈Q) : f∈Q := by
  apply (p.mem_or_mem e).resolve_left
  exact fun h => p.ne_top (Q.eq_top_of_isUnit_mem h (clear_unit n))

lemma clear_strict (cl : Clears B) (p : Q.IsPrime) (h : Q<J) :
    Q.comap (embed B)<J.comap (embed B) := by
  apply lt_of_le_not_ge (fun _ a => h.le a)
  intro t
  apply h.not_ge
  intro x hx
  obtain ⟨b,q,n,e⟩ := cl x
  apply clear_down p n
  rw [←e]
  exact t (show embed B q∈J by rw [e];exact J.mul_mem_left _ hx)

lemma clear_height (cl : Clears B) (p : Q.IsPrime) (n : ℕ)
    (ht : (Q.comap (embed B)).height≤↑n) : Q.height≤↑n := by
  induction n generalizing Q with
  | zero =>
    apply Ideal.height_le_iff.mpr
    exact fun _ r h => False.elim (not_lt_zero
      (Ideal.height_le_iff.mp ht _ (Ideal.comap_isPrime _ _) (clear_strict cl r h)))
  | succ n ih =>
    apply Ideal.height_le_iff.mpr
    intro J r h
    have v := Ideal.height_le_iff.mp ht _ (Ideal.comap_isPrime _ _) (clear_strict cl r h)
    rw [Nat.cast_add,Nat.cast_one] at v ⊢
    exact (ENat.lt_add_one_iff (by simp)).mpr
      (ih r ((ENat.lt_add_one_iff (by simp)).mp v))
end
end Three
