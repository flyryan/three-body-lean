import OpenFamilyFinal

/-! Physical hulls for unequal outer masses and for all scalene limits. -/
namespace Three.OpenOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


/-- The third relative speed differs from both of the others. A tie between the first
two speeds is allowed when the two outer masses differ. -/
def allowed (m : Data) (b : Point) := Scalene b ∨ (Window b ∧ m.m₁ ≠ m.m₃)

lemma allowed.apart (a : allowed m b) : Apart b :=
  a.elim (fun h=>h.apart) (fun h=>h.1.apart)

variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : allowed m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c i j a l

theorem complete (k : (p s,w s)∈m.shell E ℓ) : exactOn m (p s,w s) E ℓ := by
  rcases a with h|⟨h,e⟩
  · intro n y
    by_cases d : n=0
    · subst n
      rw [Geometry,ite_eq_left rfl] at y
      exact (RateDate.ambient _ _ _).le.trans (ExitSpatial.hull c i j h l k y).ge
    rw [Geometry,ite_eq_right d] at y
    exact (ExitFlat.complete c i j h l ⟨k,y⟩ d).ge
  exact OpenLaw.unequal c i j h l k e

theorem classify (k : (p s,w s)∈m.shell E ℓ) :
    (ℓ≠0 ∧ (∀ t∈I,outside (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (m.shell E ℓ) 4) ∨
    (∃ n : V ℝ,n≠0 ∧ (∀ t∈I,inPlane n (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (slice m E ℓ n) 6) :=
  OpenLaw.classify c i k (complete c i j a l k)

end
end Three.OpenOutcome
