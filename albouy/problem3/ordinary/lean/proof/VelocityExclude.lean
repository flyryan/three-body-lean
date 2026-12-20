import VelocityCorrection

/-! Exclusion of every polynomial of positive velocity degree
whose radial specialization is nonzero. -/
namespace Three.ZPlane
noncomputable section
open Polynomial UV
variable {K E : Type*} [Field K] [Field E]
  {φ : K[X] →+* E} {q : Coordinates E}

lemma regular_quotient (nt : q.t≠0) {v : E} (a : v∈φ.range) (m : ℕ) :
    Regular φ q.t (v/q.t^m) :=
  ⟨m,by rw [mul_div_cancel₀ _ (pow_ne_zero _ nt)];exact a⟩

lemma fraction_parameter (K : Type*) [Field K] :
    Parameter (algebraMap K[X] (FractionRing K[X])) := by
  let j := algebraMap K[X] (FractionRing K[X])
  have h : Function.Injective j := IsFractionRing.injective _ _
  refine ⟨h,?_⟩
  intro x
  obtain ⟨p,u,r,e⟩ := IsFractionRing.div_surjective K[X] x
  have n := (map_ne_zero_iff _ h).mpr (nonZeroDivisors.ne_zero r)
  exact ⟨p,u,n,(eq_div_iff n).mp e.symm⟩

namespace Body
variable {k : Type*} [Field k] [CharZero K] {P : Body K} {ι : k →+* K}
  {D : UV K → UV K}
namespace PlanarChart
variable [CharZero E] (h : P.PlanarChart ι.range φ q) (d : P.Scaled ι.range D)
include h d

lemma exclude_even {p : UV K} {a : K} (e : D p=c a*p)
    (nz : radial P.x P.r p≠0) (low : 2≤(sky φ q.t p).natDegree) : False := by
  let W := P.map (φ.comp C)
  let v := sky φ q.t p
  have s : W.spin q v=C (φ (C a))*v := by
    rw [show W.spin q v=sky φ q.t (D p) from (h.scaled d p).symm,e,map_mul,sky_c]
  have nt := h.tests.nt
  obtain ⟨m,r,l⟩ := d.multiplier h.model nz e
  rw [←sky_degree h.toParameter nt] at l
  obtain ⟨i,u⟩ : ∃ i, v.natDegree=i+2 := ⟨v.natDegree-2,(Nat.sub_add_cancel low).symm⟩
  have t := W.spin_middle q (m:=i) s
  have co : φ (C a)=(m:E)*(2*(q.c*W.bend q)-W.rate q) := by
    change (φ.comp C) a=_
    rw [r,map_mul,map_natCast,h.torque]
  have lead := W.spin_lead q nt s
  have g : v.coeff (i+2)=v.leadingCoeff := by rw [←u,coeff_natDegree]
  rw [g,co] at t
  have dt : q.stream q.t=0 := by norm_num [Coordinates.t,q.along]
  have lt : W.lower q q.t=(q.c*W.bend q)*q.t := by
    rw [(lower_coords (q:=q) W).2.2.1];ring
  obtain ⟨z,t'⟩ := correct q.law (W.lowerLaw q) nt dt lt lead t
  have g0 : v.leadingCoeff∈φ.range := sky_mem φ h.mt p v.natDegree
  have k0 : v.coeff i∈φ.range := sky_mem φ h.mt p i
  have dn : q.stream ((i:E)+2-m)=0 := by
    rw [q.law.sub,q.law.add,nat_fixed q.law,nat_fixed q.law,two q.law,add_zero,sub_zero]
  have bad := h.obstruction dn (regular_quotient nt g0 _) z (regular_quotient nt k0 _) t'
  have n : ((i:E)+2-m)≠0 := by
    apply sub_ne_zero.mpr
    have mm : i+2≠m := by change 2*m≤v.natDegree at l;omega
    exact_mod_cast mm
  have np : p≠0 := fun z => nz (by rw [z,map_zero])
  have v0 := (map_ne_zero_iff _ (sky_injective h.toParameter nt)).mpr np
  exact mul_ne_zero n (div_ne_zero (leadingCoeff_ne_zero.mpr v0)
    (pow_ne_zero _ nt)) bad

theorem exclude {p : UV K} (st : p∣D p) (nz : radial P.x P.r p≠0) :
    p=c (initial p) := by
  apply sky_constant h.toParameter h.tests.nt
  by_contra v
  obtain ⟨f,e⟩ := st
  obtain ⟨w,a,k,n,l⟩ := h.even d nz (Nat.pos_of_ne_zero v) (e.trans (mul_comm _ _))
  exact h.exclude_even d k n l

end PlanarChart

theorem Scaled.radial (M : P.Model ι.range) (d : P.Scaled ι.range D)
    {p : UV K} (st : p∣D p) (nz : UV.radial P.x P.r p≠0) : p=c (initial p) := by
  let E := FractionRing K[X]
  let φ := algebraMap K[X] E
  let : CharZero E := ⟨by
    intro m n e
    have g : (φ.comp C) (m:K)=(φ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((φ.comp C).injective g)⟩
  obtain ⟨q,h⟩ := M.chart (fraction_parameter K)
  exact h.exclude d st nz

end Body
end
end Three.ZPlane
