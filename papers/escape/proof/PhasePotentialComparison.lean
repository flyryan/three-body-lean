import PhasePotentialLengths

/-! The midpoint minimizes both other lengths at a fixed base. -/
namespace Three.PhasePotential
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


lemma base_pos (b : B t q≠0) : 0<RealPhase.dist q t := by
  have e:=(base_sq t q).symm
  have f:=Umbilic.pos b
  rw [e] at f
  exact lt_of_le_of_ne (d_nn _ _) (by intro z;rw [←z] at f;norm_num at f)

lemma lower (t : Edge) (q : Point) : RealPhase.dist q t ≤ span t q := by
  rw [←sq_le_sq₀ (d_nn _ _) (s_nn _ _),base_sq,span_sq]
  exact le_add_of_nonneg_right (RealPhase.sq_nonneg _)

lemma fixed_iff (t : Edge) (q : Point) :
    RealPhase.dist q t = span t q ↔ Axial.H t q=0 := by
  rw [←sq_eq_sq₀ (d_nn _ _) (s_nn _ _),base_sq,span_sq]
  constructor
  · intro g
    by_contra n
    exact (ne_of_lt (lt_add_of_pos_right _ (Umbilic.pos n))) g
  intro u
  rw [u,zero_dot,add_zero]

lemma apart (b : B t q≠0) (k : B t q ⋆₃ Axial.H t q=0) : Apart q := by
  intro i
  by_cases e:i=t
  · exact e.symm ▸ (base_pos b).ne'
  have g:=(base_pos b).trans_le (lower t q)
  rw [←equal k i e] at g
  intro r
  rw [r,mul_zero] at g
  exact lt_irrefl _ g

lemma perp (l : ℓ≠0) (a : Aligned t j ℓ q) : B t q ⋆₃ Axial.H t q=0 := by
  have u:=PhaseExclusion.perpendicular l a.1 a.2
  cases j
  · exact u
  exact (dot_comm _ _).trans u

end
end Three.PhasePotential
