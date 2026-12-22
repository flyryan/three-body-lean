import PlaneClosed

namespace Three.ZPlane
noncomputable section
open Polynomial SquareClasses

/-- A one-variable fraction field, with its displayed injection. -/
structure Parameter {K E : Type*} [Field K] [Field E] (φ : K[X] →+* E) : Prop where
  inj : Function.Injective φ
  cover : ∀ x : E, ∃ p q, φ q≠0 ∧ x*φ q=φ p

variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E}

lemma Parameter.generate (w : Parameter φ) {S : Subring E} (f : FieldInside S)
    (z : φ X∈S) (h : ∀ a, φ (C a)∈S) : ∀ x, x∈S := by
  have all (p) : φ p∈S := by
    induction p using Polynomial.induction_on' with
    | add a b i j => rw [map_add];exact S.add_mem i j
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact S.mul_mem (h _) (S.pow_mem z _)
  intro x
  obtain ⟨p,q,n,e⟩ := w.cover x
  obtain ⟨u,a,b⟩ := f _ (all q) n
  simpa only [←e,mul_assoc,b,mul_one] using S.mul_mem (all p) a

lemma Parameter.closed (φ : K[X] →+* E) {D : E → E} (d : Law D)
    (z : D (φ X)∈φ.range) (h : ∀ a, D (φ (C a))∈φ.range) :
    ∀ x∈φ.range, D x∈φ.range := by
  let S := kept φ.range d
  have all (p) : φ p∈S := by
    induction p using Polynomial.induction_on' with
    | add a b i j => rw [map_add];exact S.add_mem i j
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact S.mul_mem ⟨⟨_,rfl⟩,h _⟩ (S.pow_mem ⟨⟨_,rfl⟩,z⟩ _)
  rintro _ ⟨p,rfl⟩
  exact (all p).2

namespace Body
variable {S : Subring K} {P : Body K} {q : Coordinates E}

structure PlanarChart (P : Body K) (S : Subring K) (φ : K[X] →+* E)
    (q : Coordinates E) : Prop extends Parameter φ where
  model : P.Model S
  base : ∀ x∈S, q.constant (φ (C x))
  x : φ (C P.x)=q.c
  r : φ (C P.r)=q.t+q.z*q.c
  y : φ (C P.y)=q.s-q.z*q.d
  d : φ (C P.d)=q.d
  z : φ X=q.z

namespace PlanarChart
variable (h : P.PlanarChart S φ q)
include h

lemma rt : φ (C P.r-X*C P.x)=q.t := by
  rw [map_sub,map_mul,h.x,h.z,h.r,add_sub_cancel_right]
lemma rs : φ (C P.y+X*C P.d)=q.s := by
  rw [map_add,map_mul,h.d,h.z,h.y,sub_add_cancel]
lemma mt : q.t∈φ.range := ⟨_,h.rt⟩
lemma ms : q.s∈φ.range := ⟨_,h.rs⟩
lemma mc : q.c∈φ.range := ⟨_,h.x⟩
lemma md : q.d∈φ.range := ⟨_,h.d⟩
lemma mz : q.z∈φ.range := ⟨_,h.z⟩
omit h in
lemma mr (x) : φ (C x)∈φ.range := ⟨_,rfl⟩

lemma deriv [CharZero K] (i) : ∀ x∈φ.range, q.p i x∈φ.range := by
  have c (j) : q.p i (q.v j)∈φ.range := by
    rw [q.axis];split
    · exact φ.range.one_mem
    · exact φ.range.zero_mem
  apply Parameter.closed _ (q.deriv i) (by rw [h.z];exact c _)
  have w : Rule (φ.comp C) (q.p i ∘ (φ.comp C)) := (q.deriv i).pre (φ.comp C)
  apply h.model.restrict w φ.range (fun _ => ⟨_,rfl⟩)
  · intro x m
    change q.p i (φ (C x))∈_
    rw [h.base x m i];exact φ.range.zero_mem
  all_goals simp only [Function.comp_apply,RingHom.comp_apply,h.x,h.r,h.y,h.d,
    (q.deriv i).add,(q.deriv i).sub,prodD (q.deriv i)]
  · exact c _
  · exact φ.range.add_mem (c _) (φ.range.add_mem (φ.range.mul_mem (c _) h.mc)
      (φ.range.mul_mem h.mz (c _)))
  · exact φ.range.sub_mem (c _) (φ.range.add_mem (φ.range.mul_mem (c _) h.md)
      (φ.range.mul_mem h.mz (c _)))
  · exact c _

lemma stream [CharZero K] : ∀ x∈φ.range, q.stream x∈φ.range :=
  fun x u => φ.range.add_mem (φ.range.mul_mem h.mt (h.deriv 0 x u))
    (φ.range.mul_mem h.ms (h.deriv 1 x u))

lemma flow [CharZero K] : ∃ D, P.Flow S D ∧ ∀ f, φ (D f)=q.stream (φ f) := by
  obtain ⟨D,d,e⟩ := pull_law h.inj q.law h.stream
  refine ⟨D,⟨d,?_,?_,?_,?_,?_,?_⟩,e⟩
  · apply h.inj;rw [e,h.z,map_zero];norm_num [Coordinates.z,q.along]
  · intro x m;apply h.inj;rw [e,q.still (h.base _ m),map_zero]
  all_goals
    apply h.inj
    simp only [e,map_neg,map_mul,h.rt,h.rs,h.x,h.r,h.y,h.d,h.z,q.law.add,
      q.law.sub,prodD q.law]
    norm_num [Coordinates.t,Coordinates.s,Coordinates.z,Coordinates.c,Coordinates.d,q.along]

end PlanarChart
end Body
end
end Three.ZPlane
