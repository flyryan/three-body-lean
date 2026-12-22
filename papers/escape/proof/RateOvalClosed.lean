import RateOvalBounds

/-! The allowed relative velocities at fixed valid positions form a closed set. -/
namespace Three.RateOval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateInput
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def sectionAt (m : Data) (S : Set Snapshot) (q : Triple) : Set Point :=
  {w | (q,m.body w)∈S}

lemma continuous_aux (q : Triple) (m : Data) :
    Continuous (fun w : Point=>extend q (m.body w)) := by
  apply continuous_pi
  rintro (i|i)
  · simp only [RateInput.extend,Sum.elim_inl,m.body_pair]
    exact continuous_apply i
  simp only [RateInput.extend,Sum.elim_inr]
  exact continuous_const

lemma closed (k : q.apart) (d : m.Centered q) (a : m.algebraicOnEnergy h S) :
    IsClosed (sectionAt m S q) := by
  obtain ⟨N,p,j⟩:=a
  have u : sectionAt m S q =
      {w : Point | read q (extend q (m.body w)) (target m h p)=0} := by
    ext w
    change (q,m.body w)∈S ↔ read q (extend q (m.body w)) (target m h p)=0
    have y := extension k (m.body w)
    rw [j _ ⟨k,d,m.body_centered w⟩,roots,y.2,m.body_pair,and_iff_right y.1]
  rw [u]
  exact isClosed_eq ((SamplePoint.polynomial _ _).comp (continuous_aux _ _)) continuous_const

end
end Three.RateOval
