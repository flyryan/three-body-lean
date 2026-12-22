import OpenFamilyPrime

/-! A single exceptional placement date is the most any preserved family can have. -/
namespace Three.OpenFamily
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


theorem observed (c : m.CartesianMotion I p w) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (a : Apart b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S) (x : exactOn m (p s,w s) E ℓ) :
    (∀ t∈I,(instant (p t) (w t) ∧ ℓ≠0 ∧ {v : Triple | (p t,v)∈S}={w t}) ∨
      (¬instant (p t) (w t) ∧ Oval.Full S (p t))) ∧
    RateDate.dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} ∧
    (RateDate.dates I p S).Subsingleton := by
  have B : ∃ n : V ℝ, Trace.hull m (p s,w s)=slice m E ℓ n := by
    rcases OpenLaw.classify c i (k r₀) x with ⟨_,_,u⟩|⟨n,_,_,u⟩
    · exact ⟨0,u.1.trans (RateDate.ambient _ _ _).symm⟩
    exact ⟨n,u.1⟩
  obtain ⟨n,H⟩:=B
  have d:=Trace.smallest k e o r₀
  have v:=Trace.contains_arc c i
  rw [H] at d v
  have u (t) (h : t∈I) : (p t,w t)∈slice m E ℓ n:=v (Trace.holds h)
  have F (t) (h : t∈I) : m.energy (p t) (w t)=E:=(u t h).1.2.1
  have g:=RateVirial.energy_nonneg j a l F
  have y : RateDate.dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} := by
    ext t
    exact and_congr_right fun h=>finite_iff (u t h) d k
  refine ⟨?_,y,by rw [y];exact RateVirial.unique c g F⟩
  intro t h
  exact (dichotomy (u t h) d k).imp_left
    fun v=>⟨v.1,RateDate.spinning (u t h).1 g v.1,v.2⟩

end
end Three.OpenFamily
