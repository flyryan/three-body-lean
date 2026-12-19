module

public import Tilt.Point
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure

/-! One extra rotating coordinate. -/
@[expose] public section
noncomputable section
namespace Tilt
open Polynomial IntermediateField

variable {F B : Type} [Field F] [Field B] [Algebra B F] {t z : F}

theorem exchange (ht : Transcendental B t) (hz : Transcendental (adjoin B {t}) z) :
    Transcendental (adjoin B {z}) t := by
  have h₁ : AlgebraicIndepOn B id ({t} : Set F) := by
    unfold AlgebraicIndepOn
    exact (algebraicIndependent_singleton_iff (x:=fun a : ({t} : Set F) => id a.val) ⟨t,rfl⟩).mpr ht
  have h₂ := h₁.insert (i:=z) (by
    rw [Set.image_id]
    exact transcendental_adjoin_iff.mp hz)
  have hn : t ∉ ({z} : Set F) := by
    intro e
    obtain rfl : t = z := e
    exact hz (isAlgebraic_algebraMap (AdjoinSimple.gen B t))
  rw [Set.pair_comm] at h₂
  have h₃ := ((AlgebraicIndepOn.insert_iff hn).mp h₂).2
  rw [Set.image_id] at h₃
  exact transcendental_adjoin_iff.mpr h₃

variable (D : Derivation ℤ F F)

def Kills (B : Type) [Field B] [Algebra B F] := ∀ u : B, D (algebraMap B F u) = 0

theorem stable_adjoin (h : Kills D B) (hz : D z ∈ adjoin B {z}) :
    ∀ u : adjoin B {z}, ∃ v : adjoin B {z}, D (u:F) = (v:F) := by
  suffices ∀ x ∈ adjoin B {z}, D x ∈ adjoin B {z} from
    fun u => ⟨⟨_,this _ u.property⟩, rfl⟩
  intro x hx
  let L := adjoin B ({z} : Set F)
  induction hx using adjoin_induction with
  | mem x h => obtain rfl : x = z := h; exact hz
  | algebraMap a => rw [h]; exact L.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
  | inv x hx ih =>
    rw [D.leibniz_inv,smul_eq_mul]
    exact L.mul_mem (L.neg_mem (pow_mem (L.inv_mem hx) 2)) ih
  | mul x y hx hy dx dy =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact L.add_mem (L.mul_mem hx dy) (L.mul_mem hy dx)

theorem Kills.chain (h : Kills D B) (p : B[X]) (t : F) :
    D (aeval t p) = aeval t (derivative p) * D t := by
  induction p using Polynomial.induction_on with
  | C a => simp [h a]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = p at *
    rw [map_mul, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul, ih, derivative_mul,
      derivative_X, mul_one, map_add, map_mul, aeval_X]
    ring

theorem Kills.trans [CharZero B] (h : Kills D B) (ht : D t ≠ 0) :
    Transcendental B t := by
  intro a
  have f := minpoly.aeval B t
  have g := h.chain D (minpoly B t) t
  rw [f,map_zero] at g
  exact mul_ne_zero ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero f) ht
    g.symm

end Tilt
