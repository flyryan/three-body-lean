module

public import Tilt.Order
public import Mathlib.FieldTheory.Separable

/-! The order of a derivation on a discrete valuation ring of residue characteristic zero. -/
@[expose] public section
noncomputable section
namespace Tilt.Place
open Polynomial

variable {F B : Type} [Field F] [Field B] {P : Place F} {D : Derivation ℤ F F}
  {c : B →+* F} {i : B →+* P.k} {m : ℤ}

/-- Coefficients need only have regular derivatives. -/
structure Base (P : Place F) (D : Derivation ℤ F F) (c : B →+* F) (i : B →+* P.k) : Prop where
  at0 : ∀ z, P.At (c z) 0 (i z)
  reg : ∀ z, D (c z) ∈ P.O
  sep : ∀ u : P.O, ∃ p : B[X], p.eval₂ i (P.red u) = 0 ∧
      (derivative p).eval₂ i (P.red u) ≠ 0

def Floor (P : Place F) (D : Derivation ℤ F F) (m : ℤ) : Prop :=
  ∀ {x}, x ∈ P.O → P.Bound (D x) m

theorem Base.chain (h : P.Base D c i) (hm : m < 0) (p : B[X]) {x : F} {a b : P.k}
    (hx : P.At x 0 a) (hd : P.At (D x) m b) :
    P.At (p.eval₂ c x) 0 (p.eval₂ i a) ∧
    P.At (D (p.eval₂ c x)) m ((derivative p).eval₂ i a * b) := by
  induction p using Polynomial.induction_on with
  | C u =>
    simp only [eval₂_C, derivative_C, eval₂_zero, zero_mul]
    exact ⟨h.at0 u, (P.coeff (h.reg u)).down hm⟩
  | add p q hp hq =>
    simp only [eval₂_add, map_add, add_mul]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C r * X ^ n = p at *
    simp only [eval₂_mul, eval₂_X, derivative_mul, derivative_X, mul_one, eval₂_add,
      D.leibniz, smul_eq_mul]
    exact ⟨ih.1.smul hx, ((ih.1.smul hd).add (hx.smul ih.2)).change (by ring)⟩

theorem Floor.zero (h : P.Floor D m) (hp : P.At (D P.pi) m 0)
    {x : F} (hx : P.At x 0 0) : P.At (D x) m 0 := by
  obtain ⟨a,u,e,-⟩ := hx.up
  rw [e, zero_add, zpow_one, D.leibniz, smul_eq_mul, smul_eq_mul]
  have bv := h u.property
  exact ((P.pi_at.bound.mul bv).down (m:=m) (by omega)).zeroAdd
    (((P.basic u).smul hp).change (mul_zero _))

theorem Base.next (h : P.Base D c i) (hm : m < 0) (g : P.Floor D m)
    (hp : P.At (D P.pi) m 0) : P.Floor D (m+1) := by
  intro x hx
  obtain ⟨b,hb⟩ := g hx
  obtain ⟨p,hp₁,hp₂⟩ := h.sep ⟨x,hx⟩
  obtain ⟨f,d⟩ := h.chain hm p (P.coeff hx) hb
  have hz := d.unique (g.zero hp (f.change hp₁))
  exact (hb.change ((mul_eq_zero.mp hz).resolve_left hp₂)).up

theorem tame {m : ℤ} (h : P.Base D c i) (g : P.Floor D m) (hm : m ≤ 0) :
    P.Tangent D ∨ Nonempty (P.Ram D) := by
  have hpi : P.pi ∈ P.O := P.coe_p ▸ P.p.property
  obtain ⟨u,hu⟩ := g hpi
  by_cases hz : u = 0
  · subst u
    rcases hm.eq_or_lt with rfl|hlt
    · exact .inl ⟨fun hx => (g hx).mem, g.zero hu⟩
    · exact tame (m:=m+1) h (h.next hlt g hu) (by omega)
  · exact .inr ⟨⟨1-m,u,by omega,hz,hu.shift (by omega),by
        rw [show 1-(1-m) = m by omega]
        exact fun hx => g hx⟩⟩
termination_by (-m).toNat
decreasing_by omega

end Tilt.Place
