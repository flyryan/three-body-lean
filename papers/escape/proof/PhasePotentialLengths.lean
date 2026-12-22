import PhaseBarrierFinal

/-! For perpendicular base and doubled altitude the other sides have a common length. -/
namespace Three.PhasePotential
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def span (t : Edge) (q : Point) :=
  Real.sqrt (B t q ⋆₃ B t q+Axial.H t q ⋆₃ Axial.H t q)

lemma span_sq (t : Edge) (q : Point) :
    span t q ^ 2=B t q ⋆₃ B t q+Axial.H t q ⋆₃ Axial.H t q :=
  Real.sq_sqrt (add_nonneg (RealPhase.sq_nonneg _) (RealPhase.sq_nonneg _))

lemma base_sq (t : Edge) (q : Point) :
    RealPhase.dist q t ^ 2=B t q ⋆₃ B t q := Axial.length q t

lemma span_eq (k : B t q ⋆₃ Axial.H t q=0) (i : Edge) (n : i≠t) :
    (2*RealPhase.dist q i)^2=span t q^2 := by
  rw [mul_pow,Axial.length,span_sq]
  cases t <;> cases i <;> try exact (n rfl).elim
  all_goals
    simp only [B,Axial.H,sides,dot_add,add_dot,dot_sub,sub_dot,
      dot_comm (q ∘ Sum.inr) (q ∘ Sum.inl)] at k ⊢
    first | linear_combination 2*k | linear_combination -2*k

lemma d_nn (q : Point) (t : Edge) : 0≤RealPhase.dist q t := Real.sqrt_nonneg _
lemma s_nn (t : Edge) (q : Point) : 0≤span t q := Real.sqrt_nonneg _

lemma equal (k : B t q ⋆₃ Axial.H t q=0) (i : Edge) (n : i≠t) :
    2*RealPhase.dist q i=span t q := by
  have u:=span_eq k i n
  exact (sq_eq_sq₀ (mul_nonneg zero_le_two (d_nn _ _)) (s_nn _ _)).mp u

end
end Three.PhasePotential
