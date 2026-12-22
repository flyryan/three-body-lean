import FreedomLower
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Split a Cartesian prime into its contracted position equations and
a velocity ideal over the coordinate domain of the positions. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
open scoped nonZeroDivisors

abbrev Cartesian := Poly R
abbrev base (P : Ideal Cartesian) : Ideal R := P.comap C
abbrev reduced (P : Ideal Cartesian) := R ⧸ base P
abbrev reduceBy (P : Ideal Cartesian) : Cartesian →+* Poly (reduced P) :=
  MvPolynomial.map (Ideal.Quotient.mk (base P))

variable {P : Ideal Cartesian}

lemma onto (P : Ideal Cartesian) : Function.Surjective (reduceBy P) :=
  MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective

lemma ker (P : Ideal Cartesian) : RingHom.ker (reduceBy P)≤P := by
  rw [reduceBy,MvPolynomial.ker_map,Ideal.mk_ker]
  exact Ideal.map_comap_le

lemma base_prime (p : P.IsPrime) : (base P).IsPrime := Ideal.comap_isPrime _ _

lemma reduced_prime (p : P.IsPrime) : (P.map (reduceBy P)).IsPrime :=
  Ideal.map_isPrime_of_surjective (onto P) (ker P)

lemma still (P : Ideal Cartesian) {x : Cartesian} :
    reduceBy P x∈P.map (reduceBy P) ↔ x∈P := by
  rw [Ideal.mem_map_iff_of_surjective _ (onto P)]
  refine ⟨?_,fun g => ⟨_,g,rfl⟩⟩
  rintro ⟨y,b,v⟩
  have k : x-y∈RingHom.ker (reduceBy P) := by rw [RingHom.mem_ker,map_sub,v,sub_self]
  simpa using P.add_mem (ker P k) b

lemma disjoint (p : P.IsPrime) :
    Disjoint (↑(Submonoid.map (C (σ:=Idx)) (reduced P)⁰) : Set (Poly (reduced P))) ↑(P.map (reduceBy P)) := by
  have := base_prime p
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y,t,rfl⟩ k
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply nonZeroDivisors.ne_zero t
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change C w∈P
  apply (still P).mp
  rw [reduceBy,map_C]
  exact k

lemma quotient_height (p : P.IsPrime) :
    P.height=(base P).height+(P.map (reduceBy P)).height := by
  have := base_prime p
  have : P.LiesOver (base P) := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (base P) P]
  have v : (base P).map (algebraMap R Cartesian)=RingHom.ker (reduceBy P) := by
    rw [reduceBy,MvPolynomial.ker_map,Ideal.mk_ker,MvPolynomial.algebraMap_eq]
  rw [v]
  let e := RingHom.quotientKerEquivOfSurjective (onto P)
  have g : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker (reduceBy P)))=reduceBy P :=
    RingHom.ext fun _ => RingHom.quotientKerEquivOfSurjective_apply_mk (onto P) _
  rw [←e.height_map (P.map (Ideal.Quotient.mk (RingHom.ker (reduceBy P))))]
  change _+(Ideal.map e.toRingHom (P.map _)).height=_
  rw [Ideal.map_map,g]

end
end Three.RealPhase.Data.Freedom
