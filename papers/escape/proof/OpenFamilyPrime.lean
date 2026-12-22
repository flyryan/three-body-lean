import OpenLawFinal

/-! The hull conclusion controls all prime families on this level. -/
namespace Three.OpenFamily
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


theorem families (k : S ⊆ m.shell E ℓ) (h : (cartEquations S).IsPrime)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S) (r₀ : r∈S)
    (f : exactOn m r E ℓ) :
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S ∧
        (cartEquations S).height=(positionEquations S).height+4)) := by
  have z := Trace.smallest k e o r₀
  by_cases a : outside r
  · rw [OpenLaw.full (k r₀) f a] at z
    exact ⟨RealFibre.no_finite z,Or.inl (Subset.antisymm k z)⟩
  unfold outside at a
  push Not at a
  obtain ⟨n,d,v⟩:=a
  have g := compatible.of_point (ℓ:=ℓ) (m:=m) (h:=E) (r:=r) d ⟨k r₀,v⟩
  rw [OpenLaw.within (k r₀) f d v] at z
  have y:=of_sheet k h o e g z
  have b:=covers k h y
  refine ⟨PlanarRates.excludes b,?_⟩
  by_cases t : ℓ=0
  · exact Or.inr (Or.inr ⟨t,y,b,(SpanSpace.sufficient k h y).2⟩)
  have G : S=m.shell E ℓ ∨ S=slice m E ℓ n := by
    rw [PlaneGap.spinning m E g t]
    exact SpanSpace.angular k t ⟨_,r₀⟩ y
  exact G.imp_right fun a=>Or.inl ⟨n,d,a⟩

end
end Three.OpenFamily
