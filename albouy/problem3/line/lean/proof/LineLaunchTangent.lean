import LineLaunchPoint

/-! A straight infinitesimal variation inside a regular locus suffices for stability of its vanishing ideal. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


lemma variation {a : State} (v : regular a) (f : Phase) {w : ℝ → State}
    (v₀ : w 0=a) (d : HasDerivAt w (m.drift a) 0) :
    HasDerivAt (fun u => observe (w u) f) (observe a (m.derivative f)) 0 := by
  obtain ⟨I,z,j,k,c⟩ := m.launch v
  let F := fun b : State => observe b f
  have u : DifferentiableAt ℝ F a := (smooth_obs v f).differentiableAt one_ne_zero
  have h : HasFDerivAt F (fderiv ℝ F a) (z 0) := k.symm ▸ u.hasFDerivAt
  have e := (c.chain j f).unique (h.comp_hasDerivAt 0 (c.dif _ j))
  rw [k] at e
  rw [e]
  have g : HasFDerivAt F (fderiv ℝ F a) (w 0) := by rw [v₀]; exact u.hasFDerivAt
  exact g.comp_hasDerivAt 0 d

theorem invariant {S : Set State} (ok : ∀ a∈S, regular a)
    (w : ∀ a∈S, ∀ᶠ u : ℝ in 𝓝 0, a+u • m.drift a ∈ S) :
    m.Invariant (Vanish S) := by
  intro f hf a ha
  let z := fun u : ℝ => a+u • m.drift a
  have d : HasDerivAt z (m.drift a) 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const (m.drift a)).const_add a
  have r := variation (m:=m) (ok a ha) f (w:=z) (by simp [z]) d
  exact r.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((w a ha).mono fun _ i => vanish_iff i f hf))

end
end Three.LineLaunch
