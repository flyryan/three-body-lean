import ApsisImageClear

/-! The two sign charts use only the displayed linear denominator in the reading. -/
namespace Three.ApsisImage
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {D F G : V ℝ→ℝ} {R₁ R₂ : V ℝ→V ℝ} {E : Set (V ℝ)}


def xyz (D : V ℝ→ℝ) (R : V ℝ→V ℝ) := ∀ i,quotient D (fun x=>R x i)

lemma xyz.const (X : V ℝ) : xyz D (fun _=>X) := fun i=>(form.const (X i)).lift

lemma xyz.variable' : xyz D (fun x=>x) := fun i=>(form.coord i).lift

lemma xyz.add (x : xyz D R₁) (y : xyz D R₂) : xyz D (fun z=>R₁ z + R₂ z) :=
  fun i=>(x i).add (y i)

lemma xyz.scale (x : xyz D R₁) (y : quotient D F) : xyz D (fun z=>F z • R₁ z) :=
  fun i=>y.mul (x i)

lemma xyz.cross (x : xyz D R₁) (y : xyz D R₂) : xyz D (fun z=>R₁ z ×₃ R₂ z) := by
  intro i
  fin_cases i
  · exact ((x 1).mul (y 2)).sub ((x 2).mul (y 1))
  · exact ((x 2).mul (y 0)).sub ((x 0).mul (y 2))
  · exact ((x 0).mul (y 1)).sub ((x 1).mul (y 0))

lemma xyz.side (q : xyz D R₁) (a : ℝ) (B : V ℝ) :
    xyz D (fun x=>ApsisView.side a B (R₁ x)) :=
  (q.scale (form.const a).lift).add ((xyz.const B).cross q)

lemma xyz.join (q : xyz D R₁) (a : ℝ) (B : V ℝ) (i : Idx) :
    quotient D (fun x=>position a B (R₁ x) i) := by
  cases i with
  | inl j => exact q j
  | inr j => exact q.side a B j

lemma charts (k : ℝ) (N : V ℝ) (m : Data) (a : ℝ) (B H : V ℝ) (i : Idx ⊕ Idx) :
    quotient (fun x=>denom k x N) (fun x=>cartVars (at_sign m k H a B x N) i) := by
  let D:=fun x=>denom k x N
  have y : xyz D (fun x=>ApsisMove.speed k H x N):=
    ((xyz.const H).cross (xyz.variable'.add (xyz.const (k • N)))).scale (form.const _).lift
  have x : xyz D (fun x=>place k H x N):=
    (xyz.const N).scale ((form.const _).div (form.den k N))
  cases i with
  | inl j =>
    simp only [cartVars,Sum.elim_inl,at_sign,state_vel]
    exact y.join _ _ j
  | inr j =>
    simp only [cartVars,Sum.elim_inr,at_sign,state_pos]
    exact x.join _ _ j

end
end Three.ApsisImage
