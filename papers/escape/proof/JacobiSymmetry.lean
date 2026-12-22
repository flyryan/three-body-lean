import JacobiLift

/-! Isosceles throughout a real preserved family. The same pair of edges
works at every member, including exceptional configurations. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {S : Set Snapshot} 

def isosceles (m : Data) (S : Set Snapshot) :=
  ∃ e j : Edge, e≠j ∧ Jacobi.opposite m e=Jacobi.opposite m j ∧
    ∀ r∈S, dist r.1.pair e=dist r.1.pair j ∧ Radial.radial r e=Radial.radial r j

lemma equal_rates {ℓ : V ℝ} {e j : Edge} (s : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (q : ∀ r∈S, dist r.1.pair e=dist r.1.pair j) :
    ∀ r∈S, Radial.radial r e=Radial.radial r j := by
  have d : Radial.side e-Radial.side j∈equationsOf S := by
    rintro _ ⟨r,i,rfl⟩
    rw [map_sub,Radial.side_read (s i).1,Radial.side_read (s i).1,Radial.squares,
      Radial.squares,q r i,sub_self]
  have t := invariant_set (m:=m) (fun _ k => (s k).1) u _ d
  intro r l
  have y := t _ (Set.mem_image_of_mem relative l)
  rw [m.law.sub,Radial.time,Radial.time,map_sub,map_mul,map_mul,map_ofNat,
    Radial.rate_read (s l).1,Radial.rate_read (s l).1,sub_eq_zero] at y
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) y

theorem isosceles_of_lengths (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0)
    (l : Shape.lengths S) (n : ¬algebraicRates S) : m.isosceles S := by
  obtain ⟨e,j,t,w,v⟩ := Jacobi.equal_sides s p u b l n
  exact ⟨e,j,t,w,fun r i => ⟨v r i,equal_rates s u v r i⟩⟩

theorem isosceles_of_extra (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0)
    (a : Shape.extra m h 0 S) (n : ¬algebraicRates S) : m.isosceles S := by
  apply isosceles_of_lengths s p u b _ n
  exact Classical.byContradiction fun r => n (Shape.narrow s p u r a).2.2.1

theorem isosceles_or_finite (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0) (a : Shape.extra m h 0 S) :
    m.isosceles S ∨ (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  by_cases w : algebraicRates S
  · exact Or.inr ⟨(rates_iff p).mpr w,w,rates_finite s p w⟩
  exact Or.inl (isosceles_of_extra s p u b a w)

end
end Three.RealPhase.Data
