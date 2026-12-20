import RealFibreGeneric

/-! A preserved real algebraic family containing the launch has infinitely many real velocities on a nonempty open set. -/
namespace Three.RealFibre
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ : V ℝ} {w : Point} {r : Snapshot} {S : Set Snapshot}


open WeakRank

theorem contains_level (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (a : m.algebraicOnEnergy (m.energy r.1 r.2) S) : level m r ⊆ S := by
  obtain ⟨n,f,e⟩ := a
  intro z k
  apply (e z k.1).mpr
  refine ⟨k.2.1,?_⟩
  intro i
  have t : ∀ q ∈ S, m.Valid q → MvPolynomial.eval (cartVars q) (f i)=0 :=
    fun q ha ok => ((e q ok).mp ha).2 i
  let T := {z | m.Valid z ∧ z∈S}
  have g : m.Valid r := by
    obtain ⟨v,_,d,c,_⟩ := b.1
    rw [←d]
    exact Trace.valid c _ (Trace.holds (Set.mem_univ 0))
  have p : m.Persists T := by
    intro I q w c s t j l x
    exact ⟨Trace.valid c _ (Trace.holds l),u c j l x.2⟩
  exact b.carries (S:=T) ⟨g,y⟩ p (fun q h => t q h.2 h.1) z k

theorem real_obstruction (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (a : m.algebraicOnEnergy (m.energy r.1 r.2) S) :
    ¬finiteRates S ∧
    ∃ U : Set Point, IsOpen U ∧ U.Nonempty ∧
      ∀ w ∈ U, Set.Infinite {v : Triple | (m.body w,v)∈S} := by
  have e := contains_level b y u a
  refine ⟨no_finite e,_,open_room m (m.energy r.1 r.2) (m.angular r.1 r.2),
    exists_room _ _ _,?_⟩
  intro w t
  exact (infinite t).mono (fun _ g => e g)

theorem large {w₀ : State} (g : ImpulseBridge.Eligible m w₀) (d : ℝ) (a : 0<d) :
    ∀ᶠ ν in atTop, ∀ S : Set Snapshot, LaunchChart.launch m d ν w₀ ∈ S → m.Persists S →
      m.algebraicOnEnergy
        (m.energy (LaunchChart.launch m d ν w₀).1 (LaunchChart.launch m d ν w₀).2) S →
      ¬finiteRates S := by
  filter_upwards [WeakRank.fast g a] with ν h S r u c
  exact (real_obstruction h.conclusion r u c).1

end
end Three.RealFibre
