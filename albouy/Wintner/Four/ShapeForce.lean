module

public import Four.Shape

/-! The acceleration has the reciprocal-square scale and is nondegenerate. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {r : F} {q : Row ι F} {e f n : V F} {m : ι → F}

theorem Shape.length (t : Shape D q r e f n) (i j) :
    len (q j-q i)/r ∈ still D := by
  apply (still_iff _).mpr
  apply constant_sq
  have h := (t.constant i j).norm t.frame
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,inv_pow,
    mul_comm,←div_eq_mul_inv] at h
  rw [div_pow,len_sq]
  exact h

variable [Fintype ι]

theorem Shape.force_panel (t : Shape D q r e f n) (s : Flow D q m) (i) :
    Panel D e f (r^2 • force m q i) := by
  rw [force,Finset.smul_sum]
  refine Panel.sum _ (fun j => ?_) _
  have h := (t.constant i j).scale ((still D).mul_mem (s.fixed j)
    ((still D).pow_mem ((still D).inv_mem (t.length i j)) 3))
  rw [smul_smul]
  rw [smul_smul,inv_div,div_eq_mul_inv] at h
  have eq : r^2*(m j*(len (q j-q i))⁻¹ ^ 3) =
      m j * (r*(len (q j-q i))⁻¹)^3*r⁻¹ := by
    have := t.pos.ne'
    field_simp
  rwa [eq]

theorem Flow.peak (s : Flow D q m) (z : V F) (i : ι)
    (top : ∀ l, q l ⬝ᵥ z ≤ q i ⬝ᵥ z) :
    force m q i ⬝ᵥ z ≤ 0 := by
  rw [force,sum_dotProduct]
  apply Finset.sum_nonpos
  intro j _
  rw [smul_dotProduct,sub_dotProduct,smul_eq_mul]
  by_cases h : j=i
  · rw [h,sub_self,sub_self,mul_zero]
  have := len_pos (sub_ne_zero.mpr (s.apart j i h))
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (s.pos _).le (by positivity))
    (sub_nonpos.mpr (top _))

theorem Flow.no_null (s : Flow D q m) (z : V F)
    (fixed : ∀ i j, (force m q j - force m q i) ⬝ᵥ z = 0) (i j) :
    (q j - q i) ⬝ᵥ z = 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨a,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => q i ⬝ᵥ z)
    Finset.univ_nonempty
  obtain ⟨b,_,g⟩ := Finset.exists_min_image Finset.univ (fun i => q i ⬝ᵥ z)
    Finset.univ_nonempty
  have hb := s.peak (-z) b (by
    intro u
    rw [dotProduct_neg,dotProduct_neg,neg_le_neg_iff]
    exact g u (Finset.mem_univ _))
  rw [dotProduct_neg,neg_nonpos] at hb
  have same := sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (fixed b a))
  rw [←same] at hb
  have hle (u : ι) : m u * (len (q u-q a))⁻¹^3 * ((q u-q a) ⬝ᵥ z) ≤ 0 := by
    by_cases e : u=a
    · rw [e,sub_self,zero_dotProduct,mul_zero]
    have := len_pos (sub_ne_zero.mpr (s.apart u a e))
    rw [sub_dotProduct]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (s.pos _).le (by positivity))
      (sub_nonpos.mpr (h u (Finset.mem_univ _)))
  have eq := le_antisymm (s.peak z a (fun u => h u (Finset.mem_univ _))) hb
  rw [force,sum_dotProduct] at eq
  simp only [smul_dotProduct,smul_eq_mul] at eq
  have all (u : ι) : q u ⬝ᵥ z = q a ⬝ᵥ z := by
    by_cases e : u=a
    · rw [e]
    have ht := (len_pos (sub_ne_zero.mpr (s.apart u a e))).ne'
    have k := (Finset.sum_eq_zero_iff_of_nonpos (fun u _ => hle u)).mp eq u (Finset.mem_univ _)
    exact sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans
      ((mul_eq_zero.mp k).resolve_left (mul_ne_zero (s.pos _).ne'
        (pow_ne_zero _ (inv_ne_zero ht)))))
  rw [sub_dotProduct,all j,all i,sub_self]

end Four
