module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! A specialization may have a kernel. No map from the real field to a
finite field is used. An element must first belong to the valuation ring. -/

abbrev FieldAt (A : ValuationSubring ℝ) := ResidueField A

def Over (A : ValuationSubring ℝ) (x : ℝ) (a : FieldAt A) : Prop :=
  ∃ b : A, A.subtype b = x ∧ residue A b = a

namespace Over

variable {A : ValuationSubring ℝ} {x y : ℝ} {a b : FieldAt A}

theorem unique (p : Over A x a) (q : Over A x b) : a=b := by
  obtain ⟨c,rfl,rfl⟩ := p
  obtain ⟨d,h,rfl⟩ := q
  rw [show d=c from Subtype.ext h]

theorem eq (p : Over A x a) (q : Over A y b) (h : x=y) : a=b := p.unique (h.symm ▸ q)

theorem lift (u : A) : Over A (A.subtype u) (residue A u) := ⟨u,rfl,rfl⟩
theorem zero : Over A 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem one : Over A 1 1 := ⟨1,map_one _,map_one _⟩

theorem nat (n : ℕ) : Over A n n := ⟨n,map_natCast _ _,map_natCast _ _⟩

theorem int (n : ℤ) : Over A n n := ⟨n,map_intCast _ _,map_intCast _ _⟩

theorem nonzero (p : Over A x a) (h : a≠0) : x≠0 := fun e=>h (p.eq zero e)

theorem neg (p : Over A x a) : Over A (-x) (-a) := by
  obtain ⟨c,rfl,rfl⟩ := p
  exact ⟨-c,map_neg _ _,map_neg _ _⟩

theorem add (p : Over A x a) (q : Over A y b) : Over A (x+y) (a+b) := by
  obtain ⟨c,rfl,rfl⟩ := p
  obtain ⟨d,rfl,rfl⟩ := q
  exact ⟨c+d,map_add _ _ _,map_add _ _ _⟩

theorem sub (p : Over A x a) (q : Over A y b) : Over A (x-y) (a-b) := by
  obtain ⟨c,rfl,rfl⟩ := p
  obtain ⟨d,rfl,rfl⟩ := q
  exact ⟨c-d,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (p : Over A x a) (q : Over A y b) : Over A (x*y) (a*b) := by
  obtain ⟨c,rfl,rfl⟩ := p
  obtain ⟨d,rfl,rfl⟩ := q
  exact ⟨c*d,map_mul _ _ _,map_mul _ _ _⟩

theorem pow (p : Over A x a) (n : ℕ) : Over A (x^n) (a^n) := by
  obtain ⟨c,rfl,rfl⟩ := p
  exact ⟨c^n,map_pow _ _ _,map_pow _ _ _⟩

theorem inv (p : Over A x a) (h : a≠0) : Over A x⁻¹ a⁻¹ := by
  obtain ⟨c,rfl,rfl⟩ := p
  obtain ⟨d,g⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit c).mp h)
  exact ⟨d,eq_inv_of_mul_eq_one_right (by rw [← map_mul,g,map_one]),
    eq_inv_of_mul_eq_one_right (by rw [← map_mul,g,map_one])⟩

theorem div (p : Over A x a) (q : Over A y b) (h : b≠0) : Over A (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using p.mul (q.inv h)

theorem congr (p : Over A x a) (r : x=y) (s : a=b) : Over A y b := r ▸ s ▸ p

theorem iff : (∃ a, Over A x a) ↔ x ∈ A := by
  constructor
  · rintro ⟨a,b,rfl,-⟩
    exact b.2
  · exact fun h=>⟨_,lift ⟨x,h⟩⟩

theorem from_nonunit (h : x ∈ A.nonunits) : Over A x 0 := by
  rw [← SetLike.mem_coe,← ValuationSubring.image_maximalIdeal] at h
  obtain ⟨a,k,rfl⟩:=h
  exact ⟨a,rfl,(residue_eq_zero_iff a).mpr k⟩

end Over

end LineGuard
