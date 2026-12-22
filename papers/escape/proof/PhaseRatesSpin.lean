import PhaseRatesData

/-! Recover the two parameters from physical angular momentum, and construct the converse. -/
namespace Three.PhaseRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


theorem extract (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : r∈SpinRates.states m h ℓ t j e) :
    ∃ a b : ℝ, r.2=rate m t j ℓ (axis t (!j) r.1.pair) a b := by
  have eq:=(spin_iff l w k.1.1.2.1 k.2.1).mp k.1.2.2
  obtain ⟨a,b,d⟩:=SpinRates.split l k.2.1.2.1 eq (turns m t j l)
  exact ⟨a,b,by rw [rate,←d,centered_body _ k.1.1.2.2]⟩

theorem reconstruct (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t j ℓ e P) (n : axis t (!j) P.pair≠0) (a b : ℝ) :
    let U:=rate m t j ℓ (axis t (!j) P.pair) a b
    m.angular P U=ℓ := by
  dsimp only
  have d:=aligns m t j a b k.2.2.1.2
  apply (spin_iff (r:=(P,rate m t j ℓ (axis t (!j) P.pair) a b)) l w k.2.1
    ⟨k.2.2.1,d⟩).mpr
  dsimp only
  rw [around,cross_sum,cross_scaled,cross_self,smul_zero,zero_add,drift_cross _ _ _ n k.2.2.1.2]

theorem unique (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) (n : x≠0)
    (z : rate m t j ℓ x c f=rate m t j ℓ x a₀ b₀) :
    c=a₀ ∧ f=b₀ := by
  have h₁:=congrArg (fun V:Triple=>axis t j V.pair) z
  have h₂:=congrArg (fun V:Triple=>axis t (!j) V.pair) z
  rw [along,along] at h₁
  rw [around,around] at h₂
  exact ⟨smul_left_injective ℝ l h₁,smul_left_injective ℝ n (add_right_cancel h₂)⟩

end
end Three.PhaseRates
