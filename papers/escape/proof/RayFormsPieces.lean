import RayFormsPreserve

/-! A polynomial direction set and either a central shape or a complete order. -/
namespace Three.RayForms
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy RayClosed
variable {m : Data} {h t : ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


lemma preserve_rays : m.Persists (ApsisRay.slice m t h (fun u => Place.tests f u 0)) := by
  intro I p v c s l i j a
  have z : Straight (hull m (p s,v s)) := by
    intro b k
    change x b.1.pair ×₃ y b.1.pair=0
    rw [(LineFiber.shape a.1.1.1 a.1.2 b k).pos,cross_scaled,cross_self,smul_zero]
  have b := contains_arc c i (holds j)
  exact ⟨((ApsisEnergy.same a.1).mp b).1,by rw [one_direction a.1.1 z b];exact a.2⟩

def allowed (m : Data) (h : ℝ) (S : Set Snapshot) :=
  ∃ (n : ℕ) (f : Fin n → Restriction.R),
    (∃ t, central m t ∧ S=ApsisRay.slice m t h (fun u => Place.tests f u 0)) ∨
    (∃ σ, Collinear.Signed σ ∧ S=rows m h σ f)

def built (m : Data) (h : ℝ) (S : Set Snapshot) :=
  ∃ G : Set (Set Snapshot), G.Finite ∧ (∀ T∈G, allowed m h T) ∧ S=⋃₀ G

lemma properties (a : allowed m h T) :
    T ⊆ m.shell h 0 ∧ Straight T ∧ m.Persists T ∧ ApsisBlocks.determined m T := by
  obtain ⟨n,f,v⟩ := a
  rcases v with ⟨t,_,rfl⟩|⟨σ,_,rfl⟩
  · refine ⟨fun _ i => i.1.1,?_,preserve_rays,RayClosed.radial⟩
    intro b j
    change x b.1.pair ×₃ y b.1.pair=0
    rw [j.1.2.pos,cross_scaled,cross_self,smul_zero]
  exact ⟨fun _ i => i.1,fun _ i => (i.2.order.row i.2.valid).area,preserve_rows,RayClosed.ordered⟩

end
end Three.RayForms
