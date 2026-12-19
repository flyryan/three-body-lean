import FamilySlice

/-! A family with one remaining restriction on directions is
recovered as a Cartesian component of the restricted enlargement.
This works for any defining direction polynomial. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {S T U : Set Snapshot} {h : ℝ} {e : ℕ∞} {F : Normals}
  (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
  (c : m.algebraicOnEnergy h S) (n : ∃ r∈S, area r≠0)

lemma Enlargement.phase (E : Enlargement m h S T e) (s : S ⊆ m.shell h 0) :
    (equationsOf S).height=(equationsOf T).height+e := by
  have b := E.loss
  rwa [cartesian_count (m:=m) (fun _ k => (s k).1),
    cartesian_count (m:=m) (fun _ k => (E.family.level k).1)] at b

include s p c
lemma by_height (E : Enlargement m h S T e) (i : U ⊆ T) (b : equationsOf U≤equationsOf S)
    (d : ∀ J : Ideal Phase, J.IsPrime → equationsOf U≤J → J≤equationsOf S →
        (equationsOf T).height+e≤J.height) : component m S U := by
  let := phase_noetherian
  have q := (same_prime s).mp p
  apply recover s (i.trans E.family.level) c
  refine ⟨⟨q,b⟩,?_⟩
  intro J j u
  by_contra w
  have z := j.1
  have a := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge u w)
  have g := d J j.1 j.2 u
  rw [←E.phase s] at g
  exact (lt_irrefl _) ((ENat.add_one_le_iff (Ideal.height_ne_top z.ne_top)).mp (a.trans g))

include n
theorem recover_variable (E : Enlargement m h S T 1) (z : direction S F) :
    component m S (restrict m h T F) := by
  apply by_height (U:=restrict m h T F) s p c E (fun _ k => k.1) (dense s p E.contains n z)
  intro J j l _
  have := (same_prime E.family.level).mp E.family.prime
  exact Ideal.height_add_one_le_of_lt_of_isPrime ((strict E z).trans_le l)

theorem variable_iff (b : planeRelation S) (q : ¬onePlane S) :
    m.Persists S ↔ ∃ T, Enlargement m h S T 1 := by
  constructor
  · intro u
    obtain ⟨r,j,v⟩ := n
    obtain ⟨T,E,_⟩ := one_step ⟨s,p,⟨r,j,v⟩,u⟩ b q j v
    exact ⟨T,E⟩
  rintro ⟨T,E⟩
  obtain ⟨F,x,y⟩ := b
  exact inherits (T:=restrict m h T F) (h:=h) (ℓ:=0) (fun _ k => k.2.1)
    (restrict_motion m h E.family.motion F) (recover_variable s p c n E ⟨x,y⟩)

end
end Three.RealPhase.Data.Family
