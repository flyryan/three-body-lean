import PhaseRatesFinal

/-! All weighted squares are nonnegative. Each slope gives a solution when energy permits. -/
namespace Three.PhaseBarrier
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


lemma square_pos (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) :
    0<mu m t j*(ℓ ⋆₃ ℓ) :=
  mul_pos (PhaseKinetic.positive _ _ _) (Umbilic.pos l)

lemma nonneg (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) (n : x≠0) (a b : ℝ) :
    0≤extra m t j ℓ x a b :=
  add_nonneg (mul_nonneg (square_pos m t j l).le (_root_.sq_nonneg _))
    (mul_nonneg (square_pos m t (!j) n).le (_root_.sq_nonneg _))

lemma zero_iff (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) (n : x≠0) (a b : ℝ) :
    extra m t j ℓ x a b=0 ↔ a=0 ∧ b=0 := by
  have z:=square_pos m t j l
  have y:=square_pos m t (!j) n
  rw [extra,add_eq_zero_iff_of_nonneg (mul_nonneg z.le (_root_.sq_nonneg _))
    (mul_nonneg y.le (_root_.sq_nonneg _))]
  simp [z.ne',y.ne']

lemma solve (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) (n : x≠0) (a : 0≤c) (s : ℝ) :
    ∃ f : ℝ, extra m t j ℓ x f (s*f)=c ∧ (0<c → 0<f) := by
  let A:=mu m t j*(ℓ ⋆₃ ℓ)+mu m t (!j)*(x ⋆₃ x)*s^2
  have g : 0<A:=add_pos_of_pos_of_nonneg (square_pos m t j l)
    (mul_nonneg (square_pos m t (!j) n).le (_root_.sq_nonneg _))
  refine ⟨Real.sqrt (c/A),?_,fun b=>Real.sqrt_pos.2 (div_pos b g)⟩
  calc
    _=A*(Real.sqrt (c/A))^2:=by unfold extra A;ring
    _=c:=by rw [Real.sq_sqrt (div_nonneg a g.le),mul_div_cancel₀ _ g.ne']

end
end Three.PhaseBarrier
