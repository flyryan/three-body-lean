import RayClosedFinal

/-! The hull of any zero-momentum line arc keeps all three directed edges and both parallel velocities. -/
namespace Three.RayForms
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy RayClosed
variable {m : Data} {h t : ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


theorem signs (a : r∈m.shell h 0) (z : Straight (hull m r)) (k : b∈hull m r) :
    (∀ j, Place.bearing j b.1.pair=Place.bearing j r.1.pair) ∧
      Collinear.Row (direction b) b.2.pair := by
  obtain ⟨P,o,_⟩ := Jacobi.generic (W:=relative '' (hull m r)) ((same_prime (level a)).mp (cart_prime a))
  have w : Ruler.At m h 0 (hull m r) (germAt P) := ⟨level a,o⟩
  obtain ⟨ρ,_,q⟩ := Collinear.actual w z
  have e := one_direction a z k
  change Place.bearing .x b.1.pair=Place.bearing .x r.1.pair at e
  have v := z.fixed w.level (first_order w.valid (persistent m r)) b k
  exact ⟨fun j => by rw [q b k j,q r (seed a.1) j,e],
    (Collinear.parallel k.1).mp v.2.1,(Collinear.parallel k.1).mp v.2.2⟩

lemma preserve_rows : m.Persists (rows m h σ f) := by
  intro I p v c s t i j a
  have b := contains_arc c i (holds j)
  have k := a.2
  have g : LineLaunch.AlongLine (p s,v s) :=
    ⟨(k.order.row k.valid).area,(Collinear.parallel k.valid).mpr k.rate.1,
      (Collinear.parallel k.valid).mpr k.rate.2⟩
  obtain ⟨e,q⟩ := signs a.1 (LineLaunch.straight k.valid g) b
  have l := level a.1 b
  exact ⟨l,l.1,l.2.1,fun u => by rw [e u,k.order u,←e .x],by rw [e .x];exact k.line,q⟩

end
end Three.RayForms
