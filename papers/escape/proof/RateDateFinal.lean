import RateDateShell

/-! Finite velocity choices at the actual placements of a scalene escape. No primality is required. -/
namespace Three.RateDate
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid ExitPlane
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


def dates (I : Set ℝ) (p : ℝ → Triple) (S : Set Snapshot) :=
  {t : ℝ | t∈I ∧ Set.Finite {v : Triple | (p t,v)∈S}}

variable (c : m.CartesianMotion I p w) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (a : Scalene b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r : (p s,w s)∈S)

include c i j a l k o e r
theorem observed :
    (∀ t∈I,(instant (p t) (w t) ∧ ℓ≠0 ∧ {v : Triple | (p t,v)∈S}={w t}) ∨
      (¬instant (p t) (w t) ∧ Oval.Full S (p t))) ∧
    dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} ∧ (dates I p S).Subsingleton := by
  obtain ⟨n,H⟩:=filled c i j a l (k r)
  have d:=Trace.smallest k e o r
  have v:=Trace.contains_arc c i
  rw [H] at d v
  have u (t) (h : t∈I) : (p t,w t)∈slice m E ℓ n:=v (Trace.holds h)
  have f (t) (h : t∈I) : m.energy (p t) (w t)=E:=(u t h).1.2.1
  have g:=RateVirial.energy_nonneg j a.apart l f
  have y : dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} := by
    ext t
    exact and_congr_right fun h=>finite_iff (u t h) d k
  refine ⟨?_,y,by rw [y];exact RateVirial.unique c g f⟩
  intro t h
  exact (dichotomy (u t h) d k).imp_left fun x=>⟨x.1,spinning (u t h).1 g x.1,x.2⟩

theorem zero (z : ℓ=0) : ∀ t∈I,Oval.Full S (p t) := by
  intro t h
  have y:=(observed c i j a l k o e r).1 t h
  exact (y.resolve_left (fun x=>x.2.1 z)).2

end
end Three.RateDate
