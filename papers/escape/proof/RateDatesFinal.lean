import RateDatesOpen

/-! With pairwise distinct velocity limits the exceptional dates on the future ray form a finite set. -/
namespace Three.RateDates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice RateHull
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


theorem tail (c : m.CartesianMotion I p w) (j : s∈I)
    (u : ¬rateEquation (Trace.arc I p w) i)
    (a : ∀ᶠ t in atTop,t∈I) (d : Apart b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) :
    {t : ℝ | s≤t ∧ ¬every p w I m i t}.Finite := by
  obtain ⟨_,n,f⟩:=polynomial c j u
  apply (ExitEventually.finite c a d l n j).subset
  rintro t ⟨z,y⟩
  exact ⟨z,f t ⟨ExitEventually.after c a j z,y⟩⟩

theorem ordinary (c : m.CartesianMotion I p w) (j : s∈I)
    (a : ∀ᶠ t in atTop,t∈I) (d : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) :
    ∃ i : Idx,¬rateEquation (Trace.arc I p w) i ∧
      {t : ℝ | s≤t ∧ ¬every p w I m i t}.Finite := by
  obtain ⟨i,h⟩ := not_forall.mp (CycleHeight.free c j a d l)
  exact ⟨i,h,tail c j h a d.apart l⟩

end
end Three.RateDates
