module

public import Tilt.Residue
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! A finite generating set gives a uniform lower bound for orders of derivatives. -/
@[expose] public section
noncomputable section
namespace Tilt.Place
open Polynomial

variable {F B A : Type} [Field F] [Field B] [CommRing A] [Algebra B[X] A]
  {P : Place F} {c : A →+* F} {b : B →+* F} {D : Derivation ℤ F F}

theorem finite_bound (P : Place F) {ι : Type} (f : ι → F) (s : Finset ι) :
    ∃ m : ℤ, m ≤ 0 ∧ ∀ x ∈ s, P.Bound (f x) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | insert a s _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn⟩ : ∃ n, P.Bound (f a) n := by
      rcases P.integral (f a) with ha | ⟨n,_,ha,-,-⟩
      · exact ⟨0,ha⟩
      · exact ⟨n,ha.bound⟩
    refine ⟨min m n,(min_le_left _ _).trans hm, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hn.weaken (min_le_right _ _)
    · exact (h x hx).weaken (min_le_left _ _)

namespace Origin
variable (h : P.Origin c b) {m : ℤ}
include h

theorem poly (h₀ : ∀ z, D (b z) ∈ P.O) (hm : m ≤ 0)
    (ht : P.Bound (D (c (algebraMap B[X] A X))) m)
    (p : B[X]) : P.Bound (D (c (algebraMap B[X] A p))) m := by
  induction p using Polynomial.induction_on with
  | C z =>
    rw [h.coord]
    exact (P.coeff (h₀ z)).bound.weaken hm
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact hp.add hq
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((h.reduces _).bound.smul ht).add (h.van.bound.smul ih)

theorem lower [Module.Finite B[X] A] (h₀ : ∀ z, D (b z) ∈ P.O) :
    ∃ m : ℤ, m ≤ 0 ∧ P.Floor D m := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=B[X]) (M:=A)
  obtain ⟨m,hm,hf⟩ := P.finite_bound (fun x => D (c x)) (insert (algebraMap B[X] A X) s)
  have ht := h.poly h₀ hm (hf _ (Finset.mem_insert_self _ _))
  have gen (x : A) : P.Bound (D (c x)) m := by
    have hx : x ∈ Submodule.span B[X] (↑s : Set A) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact hf _ (Finset.mem_insert_of_mem hy)
    | zero => rw [map_zero,map_zero]; exact (P.zero m).bound
    | add y z _ _ hy hz => rw [map_add,map_add]; exact hy.add hz
    | smul a y _ hy =>
      rw [Algebra.smul_def, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      exact ((h.reduces _).bound.smul hy).add ((h.reduces _).bound.smul (ht a))
  refine ⟨m,hm,?_⟩
  intro x hx
  obtain ⟨a,u,eq,hu,hm⟩ := h.fraction x hx
  have g := congrArg D eq
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at g
  rw [show D x = (D (c a) - x * D (c u)) * (c u)⁻¹ by
    rw [← g,add_sub_cancel_left]; field_simp]
  exact ((gen a).sub ((P.coeff hx).bound.smul (gen u))).mul0 (P.coeff hm).bound

theorem dichotomy [CharZero B] [Module.Finite B[X] A] (h₀ : ∀ z, D (b z) ∈ P.O) :
    P.Tangent D ∨ Nonempty (P.Ram D) := by
  obtain ⟨m,hm,hf⟩ := h.lower h₀
  apply tame (c:=b) (i:=h.baseMap) _ hf hm
  exact ⟨P.specialized _ h.incl,h₀,h.separable⟩

end Origin
end Tilt.Place
