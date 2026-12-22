import IsoGlobalPlace

/-! A cofactor on the covering line takes the same value at the two branch points. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


open LineValue
variable {h F : E}

structure Conditions (φ : K[X] →+* E) (D Z : E → E) (A H : E) : Prop where
  away : off_zero φ D Z A H
  here : φ X * A ∈ atPrime φ prime_X
  start : H ∈ atPrime φ prime_X
  far : bounded φ H
  speed : bounded φ (D A)
  slope : bounded φ (A / φ X)

theorem even (t : LineField.Chart φ D Z δ)
    (o : Conditions φ D Z A H) (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (e : D L = cofactor (IsoResidue.along D Z A) H N c) :
    ∃ k l : K, cofactor (IsoResidue.along D Z A) H N c =
      φ (C k) + φ (C l) / φ X^2 :=
  exact_form t (finite t o.away o.here o.start r e)
    (infinity t r.last o.far o.speed o.slope) e

theorem same (t : LineField.Chart φ D Z δ)
    (o : Conditions φ D Z A H) (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (e : D L = cofactor (IsoResidue.along D Z A) H N c) :
    ∃ k : K, Value (place t 1) (cofactor (IsoResidue.along D Z A) H N c) k ∧
      Value (place t (-1)) (cofactor (IsoResidue.along D Z A) H N c) k := by
  obtain ⟨j,l,v⟩:=even t o r e
  rw [v]
  exact ⟨_,at_unit t j l (by norm_num),at_unit t j l (by norm_num)⟩

theorem impossible (t : LineField.Chart φ D Z δ)
    (o : Conditions φ D Z A (h+F)) (da : Z A=0) (e : D h=0) (j : Z h=0)
    (f : Z F= -F) (w : h+F≠0)
    (m : IsoResidue.Branch (place t 1).S (place t 1).u A F D Z)
    (n : IsoResidue.Branch (place t (-1)).S (place t (-1)).u A F D Z)
    (vp : Value (place t 1) (D A*F) b) (vq : Value (place t (-1)) (D A*F) (-b))
    (nb : b≠0) (r : Recurrence D (IsoResidue.along D Z A) (h+F) N c) (k : 0<N) :
    False := by
  obtain ⟨_,i,l⟩:=same t o r (primitive t.dx t.dy e j f w r)
  obtain ⟨z,u⟩:=LineField.constant t e
  have y (x : K) : h ∈ (place t x).S := u.symm ▸ (at_c t x z).reg
  exact IsoResidue.obstruction t.dx t.dy da e j f w r k m n (y 1) (y (-1)) vp vq nb i l
end
end Three.IsoGlobal
