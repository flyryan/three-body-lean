import ApsisPortMirror

/-! All twelve state variables have rational restrictions on a moving-heading chart. -/
namespace Three.ApsisPort
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {X₁ X₂ : ℝ→V ℝ} {g : ℝ→ℝ}


lemma triple.side (q : triple X₁) (a : ℝ) (B : V ℝ) :
    triple (fun s=>ApsisView.side a B (X₁ s)) :=
  (q.scale (.const a)).add ((const B).cross q)

lemma triple.join (q : triple X₁) (a : ℝ) (B : V ℝ) (i : Idx) :
    Regular fun s=>position a B (X₁ s) i := by
  cases i with
  | inl j => exact q j
  | inr j => exact q.side a B j

lemma coords (q : triple X₁) (d : denom k A (X₁ 0)≠0) (h : denom k A (X₁ 1)≠0)
    (m : Data) (a : ℝ) (B H : V ℝ) (i : Idx ⊕ Idx) :
    Regular fun s=>cartVars (at_sign m k H a B A (X₁ s)) i := by
  have z : Regular (fun s=>denom k A (X₁ s)):=(Regular.const k).add (q.dot (const A))
  have y : triple (fun s=>ApsisMove.speed k H A (X₁ s)):=
    ((const H).cross ((const A).add (q.scale (.const k)))).scale (.const _)
  have x : triple (fun s=>place k H A (X₁ s)):=
    q.scale ((Regular.const _).div z d h)
  cases i with
  | inl j =>
    simp only [cartVars,Sum.elim_inl,at_sign,state_vel]
    exact y.join _ _ j
  | inr j =>
    simp only [cartVars,Sum.elim_inr,at_sign,state_pos]
    exact x.join _ _ j

end
end Three.ApsisPort
