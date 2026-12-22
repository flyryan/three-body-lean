import LineCatalogFinal

/-! Two leading equations in a rational parameter on the square-root cover. -/
namespace Three.IsoResidue
noncomputable section
open LinePole LogPole
variable {E : Type*} [Field E] [CharZero E] {D Z : E → E} {S : Subring E}
  {A F h L X u P Q J R B : E} {N : ℕ} {c : ℕ → E}


def along (D Z : E → E) (A : E) (x : E) := D A * Z x - A * D x

omit [CharZero E] in
lemma law (d : Law D) (z : Law Z) : Law (along D Z A) := by
  constructor
  · intro a b
    simp only [along,d.add,z.add]; ring
  intro a b
  simp only [along,prodD d,prodD z,RingHom.id_apply]; ring

omit [CharZero E] in
lemma stable (d : Stable S D) (z : Stable S Z) (a : A∈S) : Stable S (along D Z A) :=
  fun _ g => S.sub_mem (S.mul_mem (d _ a) (z _ g)) (S.mul_mem a (d _ g))

omit [CharZero E] in
lemma transport (d : Law D) (z : Law Z) (e : D h=0) (j : Z h=0) (f : Z F = -F) :
    along D Z A (h+F) = -D (A*F) := by
  rw [along,z.add,d.add,e,j,f,prodD d]
  ring

omit [CharZero E] in
lemma primitive (d : Law D) (z : Law Z) (e : D h=0) (j : Z h=0) (f : Z F = -F)
    (w : h+F≠0) (r : Recurrence D (along D Z A) (h+F) N c) :
    D ((h+F)*c 1 - (N:E)*(A*F)) = cofactor (along D Z A) (h+F) N c := by
  rw [d.sub,LinePole.first d (law d z) w r,transport d z e j f,
    prodD d (N:E),LineField.number d]
  ring

end
end Three.IsoResidue
