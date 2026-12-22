import RayClosedRead

/-! The signed order of the three edges passes to physical common zeros. -/
namespace Three.RayClosed
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy ApsisBlocks
variable {m : Data} {h t : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


lemma edge (v : m.Valid r) (j : Edge) (i) :
    observe (relative r) (Place.frame j 0 (.inl i))=Place.bearing j r.1.pair i := by
  rw [←Place.shot v]
  exact congrFun (Place.readFrame (observe (relative r)) j 0) (.inl i)

lemma order (d : equationsOf S ≤ RingHom.ker (observe (relative b))) (v : m.Valid b)
    (s : ∀ r∈S, m.Valid r) (a : ∀ r∈S, Collinear.Order σ r.1.pair) :
    Collinear.Order σ b.1.pair := by
  intro j
  funext i
  have k : Place.frame j 0 (.inl i)-sc (σ j)*Place.frame .x 0 (.inl i)∈equationsOf S := by
    rintro _ ⟨r,l,rfl⟩
    rw [map_sub,map_mul,read_scalar (s _ l),edge (s _ l),edge (s _ l)]
    exact sub_eq_zero.mpr (congrFun (a r l j) i)
  have g := d k
  rw [RingHom.mem_ker,map_sub,map_mul,read_scalar v,edge v,edge v] at g
  exact sub_eq_zero.mp g

end
end Three.RayClosed
