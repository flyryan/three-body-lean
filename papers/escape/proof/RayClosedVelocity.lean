import RayClosedOrder

/-! Each edge velocity must point along the first separation. -/
namespace Three.RayClosed
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy ApsisBlocks
variable {m : Data} {h t : ℝ} {ℓ : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


open Umbilic RealPhase.Fibre

lemma passes (d : equationsOf S ≤ RingHom.ker (observe (relative b))) (v : m.Valid b)
    (s : ∀ r∈S, m.Valid r) (e : V Phase) (g : Snapshot → V ℝ)
    (read : ∀ r, m.Valid r → observe (relative r) ∘ e=g r)
    (a : ∀ r∈S, ∃ t : ℝ, g r=t • direction r) :
    ∃ t : ℝ, g b=t • direction b := by
  apply (Collinear.parallel v).mp
  have f (r : Snapshot) (i : m.Valid r) :
      observe (relative r) ∘ (LineKepler.X ×₃ e)=B .x r.1.pair ×₃ g r := by
    rw [map_cross,LineKepler.read_X i,read r i]
    rfl
  rw [←f _ v]
  funext j
  change observe (relative b) ((LineKepler.X ×₃ e) j)=0
  apply d
  rintro _ ⟨r,i,rfl⟩
  exact congrFun ((f _ (s _ i)).trans ((Collinear.parallel (s _ i)).mpr (a _ i))) j

lemma rates (d : equationsOf S ≤ RingHom.ker (observe (relative b))) (v : m.Valid b)
    (s : ∀ r∈S, m.Valid r) (a : ∀ r∈S, Collinear.Row (direction r) r.2.pair) :
    Collinear.Row (direction b) b.2.pair :=
  ⟨passes d v s LineKepler.U (fun r => x r.2.pair) (fun _ i => LineKepler.read_U i)
    (fun _ i => (a _ i).1),
   passes d v s (y velocity) (fun r => y r.2.pair)
    (fun _ i => funext fun j => congrFun (read_v i) (.inr j)) (fun _ i => (a _ i).2)⟩

end
end Three.RayClosed
