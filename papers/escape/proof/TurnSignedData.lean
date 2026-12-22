import TurnSignedRoot

/-! Explicit inputs for either sign. -/
namespace Three.TurnSigned
noncomputable section
open TurnField TurnAxis IsoParameters IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {k j h I B r s σ t : K} {N : ℕ} {c : ℕ → E}


theorem data (g : Input δ k j h r s) (d : Law δ) (sq : I^2= -1) (f : δ I=0)
    (o : σ= -1 ∨ σ=1) (m : B≠0) (l : δ B= -2*B) :
    ∃ w:K,Axis δ (shift k j) (scale k j) h (plus k j) (minus k j) (r/scale k j) s σ B w := by
  obtain ⟨a,b⟩:=avoids g.toShape o
  have t:=g.fixed d
  rcases o with rfl|rfl
  · exact ⟨_,t,by rw [d.neg,d.one,neg_zero],l,m,neg_ne_zero.mpr one_ne_zero,
      t.nz,t.du,g.read_poles.1,a,b⟩
  exact ⟨_,t,d.one,l,m,one_ne_zero,upper_ne g.toShape sq,fixed g d f,target g.toShape sq,a,b⟩

def total (φ : K[X] →+* E) (k j h r s σ B : K) :=
  IsoParameters.energy φ k j h r s + spin φ (coordinate φ k j) σ B

end
end Three.TurnSigned
