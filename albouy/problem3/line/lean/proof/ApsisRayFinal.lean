import ApsisRayPhysical

/-! For a preserved prime radial family the sole remaining restrictions are polynomials of the directed line. -/
namespace Three.ApsisRay
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial ApsisEnergy LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E} {c : ℝ →+* E}
  {m : Data} {h t k : ℝ} {b r : Snapshot} {S : Set Snapshot}


def slice (m : Data) (t h : ℝ) (J : V ℝ → Prop) :=
  {b | b∈ApsisEnergy.locus m t h 0 ∧ J (LineOrbit.direction b)}

theorem radial (a : S ⊆ ApsisEnergy.locus m t h 0)
    (i : (cartEquations S).IsPrime) (p : m.Persists S)
    (c : m.algebraicOnEnergy h S) : S=slice m t h (Collinear.ray S) := by
  have s : S ⊆ m.shell h 0 := fun _ j => (a j).1
  obtain ⟨P,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp i)
  have w : Ruler.At m h 0 S (germAt P) := ⟨s,k⟩
  refine Set.Subset.antisymm (fun _ j => ⟨a j,Collinear.realRay j⟩) ?_
  intro b j
  have r := lift w a p j.1 j.2
  rw [w.kernel] at r
  have z : relative b∈Zeros (equationsOf S) :=
    ⟨b.1.admissible.mpr j.1.1.1.1,fun _ t => r t⟩
  rw [physical_closed s c] at z
  obtain ⟨x,u,d⟩ := z
  have f := congrArg m.restore d
  rw [m.restore_rel (s u).1,m.restore_rel j.1.1.1] at f
  exact f ▸ u

theorem finite (a : S ⊆ ApsisEnergy.locus m t h 0)
    (i : (cartEquations S).IsPrime) (p : m.Persists S)
    (c : m.algebraicOnEnergy h S) :
    ∃ (n : ℕ) (f : Fin n → Restriction.R), S=slice m t h (fun u => Place.tests f u 0) := by
  obtain ⟨n,f,v⟩ := Collinear.polynomial S
  exact ⟨n,f,v ▸ radial a i p c⟩

end
end Three.ApsisRay
