import ApsisRayFinal

/-! Unit directions and their real polynomial tests are phase observations. -/
namespace Three.RayClosed
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy ApsisBlocks
variable {m : Data} {h t : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


lemma polynomial (v : m.Valid b) (p : Restriction.R) :
    observe (relative b) (MvPolynomial.eval₂ sc (Place.frame .x 0) p) =
      MvPolynomial.eval (pack (direction b) 0) p := by
  rw [Place.mapped,show (observe (relative b)).comp sc=RingHom.id ℝ from
    RingHom.ext (read_scalar v),Place.readFrame,Place.shot v,
    show observe (relative b) ∘ (0:V Phase)=0 from funext fun _ => map_zero _]
  rfl

lemma tests (d : equationsOf S ≤ RingHom.ker (observe (relative b))) (v : m.Valid b)
    (s : ∀ r∈S, m.Valid r) (a : ∀ r∈S, Place.tests f (direction r) 0) :
    Place.tests f (direction b) 0 := by
  intro j
  rw [←polynomial v]
  apply d
  rintro _ ⟨r,i,rfl⟩
  rw [polynomial (s _ i)]
  exact a r i j

lemma radial : determined m (ApsisRay.slice m t h (fun u => Place.tests f u 0)) := by
  intro b v d
  refine ⟨whole b v ?_,tests d v (fun _ i => i.1.1.1) (fun _ i => i.2)⟩
  intro p k
  apply d
  rintro _ ⟨r,i,rfl⟩
  exact k _ (Set.mem_image_of_mem _ i.1)

end
end Three.RayClosed
