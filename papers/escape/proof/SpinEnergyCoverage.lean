import SpinEnergyRates

/-! A countable exception set in the scale invariant, and an explicit test over any input field. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


variable {D : Set ℝ}

theorem covers (i : Runs m r D) : ScaleFamily.Covers m r :=
  ScaleFamily.covers i.1 (KeplerScale.single i.1 i.2.1)

theorem exists_arc (i : Runs m r D) :
    ∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0,V 0) = r ∧ m.CartesianMotion I Q V := by
  obtain ⟨I,Q,V,j,a,b,t⟩ := m.local_existence i.1
  exact ⟨I,Q,V,j,Prod.ext a b,t⟩

theorem all_matches (e : ImpulseBridge.Eligible m p) (l : D.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ h d, FixedEnergy.feasible m p h d →
      h*momentum m (FixedEnergy.start m p h d) ∉ T →
      Runs m (FixedEnergy.start m p h d) D := by
  obtain ⟨B,k,f⟩ := exceptional e l
  refine ⟨profile m p '' B,k.image _,?_⟩
  intro h d g a
  exact f h d g (fun t => a ⟨_,t,(identify e g).symm⟩)

theorem over_field (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h * momentum m (FixedEnergy.start m (q,v) h d))) :
    Runs m (FixedEnergy.start m (q,v) h d) (K : Set ℝ) := by
  have c := FieldEnergy.certifies b u e g (trans b u e g t)
  exact ⟨c.2.1.1,c.2.2.2 _ (fun _ => one_mem K)
    (fun _ => one_pos) (fun i j z => by omega), c.2.2.2⟩

end
end Three.SpinEnergy
