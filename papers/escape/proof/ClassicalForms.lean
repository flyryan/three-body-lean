import Differential

/-! The prescribed algebra consists of polynomials over the given
base field in energy and the three angular momentum components. -/
namespace Three
noncomputable section
open MvPolynomial
abbrev InvariantPolynomial (R : Type*) [CommRing R] := MvPolynomial (Option (Fin 3)) R
namespace System
variable {R K : Type*} [Field R] [Field K] (M : System R K)

def forms : Option (Fin 3) → Poly K
  | none => M.energy
  | some i => M.ang i

def classical : InvariantPolynomial R →+* Poly K := eval₂Hom (C.comp M.H.e) M.forms
lemma classical_C (a : R) : M.classical (C a)=C (M.H.e a) := eval₂Hom_C _ _ _
lemma classical_X (v) : M.classical (X v)=M.forms v := eval₂Hom_X' _ _ _
lemma classical_base (a) (ha : a∈M.P.base) : C a∈M.classical.range := by
  rw [←M.H.base] at ha
  obtain ⟨x,rfl⟩ := ha
  exact ⟨C x,M.classical_C x⟩

theorem classical_le (S : Subring (Poly K))
    (c : ∀ t∈M.P.base, C t∈S) (h : M.energy∈S) (l : ∀ i, M.ang i∈S) :
    M.classical.range ≤ S := by
  rintro _ ⟨f,rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a => rw [M.classical_C];exact c _ (by rw [←M.H.base];exact ⟨_,rfl⟩)
  | add p q hp hq => rw [map_add];exact S.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul,M.classical_X];apply S.mul_mem hp
    cases j with
    | none => exact h
    | some i => exact l i

lemma all_conserved [CharZero K] : M.classical.range ≤ M.flow_law.ker :=
  M.classical_le _ M.flowDer.dc M.conserve M.conserve_ang

lemma test [CharZero K] (Y) (y : Law Y) (s : Silent M.classical.range Y) :
    ∀ p∈M.flow_law.ker, p≠0 → Y (HC p.totalDegree p)=0 := by
  have base := s.constants M.classical_base
  have t := s M.energy ⟨X none,M.classical_X none⟩ _ M.energy_degree
  rw [M.energy_top] at t
  have l (i) : Y (M.ang i)=0 := by
    have u := s (M.ang i) ⟨X (some i),M.classical_X _⟩ _ (M.weight_ang i).totalDegree_le
    rwa [hc_hom (M.weight_ang i),ite_eq_left rfl] at u
  exact fun _ hp np => M.infinitesimal ⟨y,base⟩ t l hp np

/-- Every factor of a nonzero polynomial first integral divides a
nonzero polynomial in the four given first integrals. -/
theorem dependence [CharZero K] {f J : Poly K} (n : J≠0) (inv : M.flow J=0) (dv : f ∣ J) :
    ∃ F : InvariantPolynomial R, M.classical F≠0 ∧ f ∣ M.classical F := by
  obtain ⟨a,⟨F,rfl⟩,nz,e⟩ :=
    filter_reduce M.free M.dc M.classical_base M.all_conserved f J n dv inv M.test
  exact ⟨F,nz,e⟩

theorem multiple [CharZero K] {B : Subring K} (h : Positions M.P B)
    {I : Ideal (Poly B)} (div : Divisor I) (tan : Tangent I M.flow) :
    ∃ F : InvariantPolynomial R, M.classical F≠0 ∧
      ∀ g, embed B g=M.classical F → g∈I := by
  obtain ⟨f,_,_,loc,J,n,inv,dv⟩ :=
    divisor_integral M.H h M.free M.dc (A:=M.acceleration) div tan
  obtain ⟨F,nf,r⟩ := M.dependence n inv dv
  exact ⟨F,nf,fun g e => (loc g).mpr (e.symm ▸ r)⟩

#print axioms dependence
end System
end
end Three
