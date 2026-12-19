module

public import Four.Place

/-! With a chosen direction of squared length 1, at most one other
direction can remain bounded when the Gram matrix has a pole. -/
@[expose] public section
noncomputable section
namespace Four
variable {F : Type} [Field F] {D : Derivation ℤ F F}
    {U : ValuationSubring F} {a b B C : F}

theorem small_const (inc : (still D).toSubring ≤ U.toSubring)
    (ca : a ∈ still D) (s : a ∈ U.nonunits) : a = 0 :=
  (U.mem_nonunits_iff_or.mp s).resolve_right fun h => h (inc ((still D).inv_mem ca))

theorem small_mul (ha : a ∈ U) (hb : b ∈ U.nonunits) : a*b ∈ U.nonunits := by
  rw [U.mem_nonunits_iff_or] at hb ⊢
  rcases hb with rfl|h
  · left; exact mul_zero _
  by_cases e : a = 0
  · left; rw [e,zero_mul]
  right
  intro k
  apply h
  have eq : a * (a*b)⁻¹ = b⁻¹ := by rw [mul_inv,←mul_assoc,mul_inv_cancel₀ e,one_mul]
  exact eq ▸ U.mul_mem _ _ ha k

theorem small_cube (h : a^2 ∉ U) : a⁻¹ ^ 3 ∈ U.nonunits := by
  have n : a ∉ U := fun g => h (U.toSubring.pow_mem g _)
  have s := U.inv_mem_nonunits_iff.mpr (Or.inr n)
  rw [pow_succ,sq]
  exact U.nonunits.mul_mem (U.nonunits.mul_mem s s) s

def form (B C a b : F) := a^2 + 2*a*b*B + b^2*C

theorem normalized (inc : (still D).toSubring ≤ U.toSubring)
    (ha : a ∈ still D) (hb : b ∈ still D)
    (h : form B C a b ∈ U) (nb : b ≠ 0) : 2*(a/b)*B + C ∈ U := by
  have eq : 2*(a/b)*B + C = (form B C a b - a^2) * (b^2)⁻¹ := by
    unfold form
    field_simp
    ring
  rw [eq]
  exact U.mul_mem _ _ (U.toSubring.sub_mem h (inc (pow_mem ha 2)))
    (inc ((still D).inv_mem (pow_mem hb 2)))

theorem one_slope [CharZero F] (inc : (still D).toSubring ≤ U.toSubring)
    (h : B ∉ U ∨ C ∉ U) :
    ∃ d ∈ still D, ∀ a b, a ∈ still D → b ∈ still D → b ≠ 0 →
       form B C a b ∈ U → a - d*b = 0 := by
  by_cases he : ∃ d ∈ still D, 2*d*B + C ∈ U
  · obtain ⟨d,hd,e⟩ := he
    refine ⟨d,hd,?_⟩
    intro a b ha hb nb g
    have na := normalized inc ha hb g nb
    have ea : a/b = d := by
      by_contra notEq
      have hz := sub_ne_zero.mpr notEq
      have eq : B = (2*(a/b)*B + C - (2*d*B + C)) * (2*(a/b-d))⁻¹ := by
        apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (by norm_num) hz)).mpr
        ring
      have inB : B ∈ U := by
        rw [eq]
        exact U.mul_mem _ _ (U.toSubring.sub_mem na e)
          (inc ((still D).inv_mem ((still D).mul_mem (show (2 : F) ∈ still D by norm_num)
           ((still D).sub_mem ((still D).div_mem ha hb) hd))))
      have inC : C ∈ U := by
        have g' := U.toSubring.sub_mem e (U.mul_mem _ _
          (inc ((still D).mul_mem (show (2 : F) ∈ still D by norm_num) hd)) inB)
        rwa [add_sub_cancel_left] at g'
      exact h.elim (· inB) (· inC)
    exact sub_eq_zero.mpr ((div_eq_iff nb).mp ea)
  refine ⟨0,(still D).zero_mem,?_⟩
  intro a b ha hb nb g
  exact (he ⟨_,(still D).div_mem ha hb,normalized inc ha hb g nb⟩).elim

end Four
