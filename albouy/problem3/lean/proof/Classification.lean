import ClassicalForms
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! The ambient prime ideal is an irreducible component of a
nontrivial relation in H and L. All conclusions are in the
original phase ring, with no position denominators introduced. -/
namespace Three
noncomputable section
open MvPolynomial

section
variable {A : Type*} [CommRing A] {S : Subring A} {x y : V A}
def Inside (S : Subring A) (x : V A) := ∀ i, x i∈S
namespace Inside
lemma plus (hx : Inside S x) (hy : Inside S y) : Inside S (x+y) :=
  fun i => S.add_mem (hx i) (hy i)
lemma scale (hx : Inside S x) {c : A} (hc : c∈S) : Inside S (c • x) :=
  fun i => S.mul_mem hc (hx i)
lemma dot (hx : Inside S x) (hy : Inside S y) : x ⋆₃ y∈S :=
  S.add_mem (S.add_mem (S.mul_mem (hx 0) (hy 0)) (S.mul_mem (hx 1) (hy 1)))
    (S.mul_mem (hx 2) (hy 2))
lemma wedge (hx : Inside S x) (hy : Inside S y) : Inside S (x ×₃ y) := by
  have c (i j) := S.sub_mem (S.mul_mem (hx i) (hy j)) (S.mul_mem (hx j) (hy i))
  intro i
  fin_cases i
  · exact c 1 2
  · exact c 2 0
  · exact c 0 1
end Inside

lemma Divisor.component {I : Ideal A} (h : Divisor I) {p} (hp : p∈I) (nz : p≠0) :
    I ∈ (Ideal.span {p}).minimalPrimes :=
  ⟨⟨h.prime,(Ideal.span_singleton_le_iff_mem I).mpr hp⟩,fun J hJ le =>
    h.minimal J hJ.1 ⟨p,(Ideal.span_singleton_le_iff_mem J).mp hJ.2,nz⟩ le⟩
end

namespace System
variable {R K : Type*} [Field R] [Field K] (M : System R K)
  {B : Subring K} {I : Ideal (Poly B)}

lemma raw_first : Inside M.H.L (M.first (M.vel .x) (M.vel .y)) :=
  let a : Inside M.H.L (M.vel .x) := M.vL _
  let b : Inside M.H.L (M.vel .y) := M.vL _
  ((a.scale (M.H.constant (M.P.base.add_mem M.jc M.kc))).plus (b.scale (M.H.constant M.jc))).scale
    (M.H.constant (base_inverse M.H M.det_const))
lemma raw_second : Inside M.H.L (M.second (M.vel .x) (M.vel .y)) :=
  let a : Inside M.H.L (M.vel .x) := M.vL _
  let b : Inside M.H.L (M.vel .y) := M.vL _
  ((a.scale (M.H.constant M.jc)).plus (b.scale (M.H.constant (M.P.base.add_mem M.ic M.jc)))).scale
    (M.H.constant (base_inverse M.H M.det_const))

lemma raw_ang : Inside M.H.L M.ang :=
  (Inside.wedge (M.qL .x) M.raw_first).plus (Inside.wedge (M.qL .y) M.raw_second)
lemma raw_kin : M.kin∈M.H.L :=
  M.H.L.mul_mem (M.H.constant (base_inverse M.H (by rw [←M.H.base];exact ⟨2,map_ofNat _ _⟩)))
    (M.H.L.add_mem (Inside.dot (M.vL .x) M.raw_first) (Inside.dot (M.vL .y) M.raw_second))

lemma in_phase (h : Positions M.P B) : M.H.L ≤ (embed B).range := by
  apply M.H.induction_L
  · exact fun a ha => ⟨C (⟨a,h.const ha⟩ : B),map_C _ _⟩
  · rintro (i|i)
    · exact ⟨C (⟨M.P.x i,h.x i⟩ : B),map_C _ _⟩
    · exact ⟨C (⟨M.P.y i,h.y i⟩ : B),map_C _ _⟩
  · exact fun i => ⟨X i,map_X _ _⟩

lemma forms_in_phase (h : Positions M.P B) (inv : ∀ e, (M.rho e)⁻¹∈B) :
    M.classical.range ≤ (embed B).range := by
  have p (e) : M.pot e∈B := by
    rw [pot,div_eq_mul_inv]
    exact B.mul_mem (h.const (M.coupling e)) (inv e)
  have v : M.potential∈B := B.add_mem (B.add_mem (p .x) (p .y)) (p .z)
  exact M.classical_le _ (fun a ha => M.in_phase h (M.H.constant ha))
    ((embed B).range.sub_mem (M.in_phase h M.raw_kin) ⟨C (⟨_,v⟩ : B),map_C _ _⟩)
    (fun i => M.in_phase h (M.raw_ang i))

/-- Classification in the centered collision-free phase algebra.
No unknown factor or extension of the constants is introduced. -/
theorem classification [CharZero K] (h : Positions M.P B) (inv : ∀ e, (M.rho e)⁻¹∈B)
    (div : Divisor I) (tan : Tangent I M.flow) :
    ∃ (F : InvariantPolynomial R) (p : Poly B), F≠0 ∧ p≠0 ∧
      embed B p=M.classical F ∧ p∈I ∧ I∈(Ideal.span {p}).minimalPrimes := by
  obtain ⟨F,nf,incl⟩ := M.multiple h div tan
  obtain ⟨p,eq⟩ := M.forms_in_phase h inv (show M.classical F∈M.classical.range from ⟨_,rfl⟩)
  have np : p≠0 := fun e => nf (by rw [←eq,e,map_zero])
  have m := incl p eq
  exact ⟨F,p,fun e => nf (by rw [e,map_zero]),np,eq,m,div.component m np⟩

#print axioms classification
end System
end
end Three
