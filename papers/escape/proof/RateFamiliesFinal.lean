import RateFamiliesExceptional

/-! One relative velocity component fills a neighborhood except at finitely many future dates for every such family. -/
namespace Three.RateFamilies
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice RateHull
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


variable (c : m.CartesianMotion I p w) (j : s∈I) (o : ∀ᶠ t in atTop,t∈I)
    (d : CycleTips.ordinary b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c j o d l

theorem simultaneous :
    ∃ (i : Idx) (A : Set ℝ), A.Finite ∧ ∀ t : ℝ,s≤t → t∉A →
      ∀ (h : ℝ) (S : Set Snapshot),m.algebraicOnEnergy h S → m.Persists S →
        (p s,w s)∈S → ∃ u v : ℝ,u<(w t).pair i ∧ (w t).pair i<v ∧
          ∀ x∈Ioo u v,∃ r : Triple,(p t,r)∈S ∧ r.pair i=x := by
  obtain ⟨i,_,a⟩:=RateDates.ordinary c j o d l
  refine ⟨i,_,a,fun t g h₀ h S e v y=>?_⟩
  have k : every p w I m i t:=Classical.byContradiction fun n=>h₀ ⟨g,n⟩
  exact at_date (k h S e (contains c j v y))

theorem dates (a : m.algebraicOnEnergy h S) (v : m.Persists S)
    (y : (p s,w s)∈S) :
    (Ici s ∩ RateDate.dates I p S).Finite := by
  obtain ⟨_,_,a₀⟩:=RateDates.ordinary c j o d l
  apply a₀.subset
  intro t k
  exact ⟨k.1,fun e=>RateWidth.infinite (e h S a (contains c j v y)) k.2.2⟩

theorem trapped (a : m.algebraicOnEnergy h S) (v : m.Persists S)
    (y : (p s,w s)∈S) (g : R)
    (k : ∀ q : Triple,eval q.pair g≠0 → (fibre S q).Finite) :
    ∀ t∈I,eval (p t).pair g=0 := by
  have u : ∀ r∈Trace.arc I p w,eval r.1.pair g=0 :=
    exceptional (g:=g) (S:=S) c j (CycleHeight.free c j o d l) a (contains c j v y) k
  exact fun t z=>u (p t,w t) (Trace.holds z)

end
end Three.RateFamilies
