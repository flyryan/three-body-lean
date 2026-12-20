import SpinEnergyCoverage

/-! All feasible angular momentum magnitudes at every energy outside a countable product set. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


def SolvedMagnitude (m : Data) (D : Set ℝ) (h w : ℝ) :=
  ∃ r : Snapshot, m.energy r.1 r.2 = h ∧ momentum m r = w ∧ Runs m r D

theorem fits_iff (e : ImpulseBridge.Eligible m p) (l : 0 < J m p) :
    fits m p h w ↔ ∃ d, FixedEnergy.feasible m p h d ∧
      momentum m (FixedEnergy.start m p h d) = w := by
  refine ⟨fun a => ⟨_,feasible e a,realize e a⟩,?_⟩
  rintro ⟨d,g,rfl⟩
  exact necessary e g l

theorem generic {D : Set ℝ} (e : ImpulseBridge.Eligible m p) (l : D.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ h w, fits m p h w → h*w ∉ T →
      SolvedMagnitude m D h w := by
  obtain ⟨B,k,f⟩ := all_matches e l
  refine ⟨B,k,?_⟩
  intro h w a i
  have g := feasible e a
  exact ⟨_,FixedEnergy.hit e g,realize e a,f h _ g (by rw [realize e a];exact i)⟩

theorem explicit (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (a : fits m (q,v) h w)
    (j : Transcendental K (h*w)) : SolvedMagnitude m (K : Set ℝ) h w := by
  have g := feasible e a
  exact ⟨_,FixedEnergy.hit e g,realize e a,
    over_field b u e g (by rw [realize e a];exact j)⟩

end
end Three.SpinEnergy
