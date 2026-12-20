import SpinChartWeights

/-! The normalized position rates have a common factor. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable (h : Lift ι b d g D δ) (f : Newton P B w D)
include h f
variable (r : Weights P B ι S s b d z a)
include r


lemma Weights.rate (i : Fin 4) : Multiple (target g S) (pos g z)
    (pos g s*δ (point ι g (P.cols i))) := by
  fin_cases i
  · exact ⟨_,(target g S).mul_mem (r.cross g) (new_u _ _),drift_x h f _ r.bn r.drift⟩
  · exact ⟨_,(target g S).mul_mem (r.cross g) (new_v _ _),drift_r h f _ r.bn r.drift⟩
  · exact ⟨_,(target g S).sub_mem
      ((target g S).mul_mem (weighted g r.pr) (old g r.energy))
      ((target g S).mul_mem (new_v _ _) (r.angle g f.spin)),drift_y h f _ r.bn r.drift⟩
  · exact ⟨_,(target g S).sub_mem
      ((target g S).mul_mem (new_u _ _) (r.angle g f.spin))
      ((target g S).mul_mem (weighted g r.px) (old g r.energy)),drift_d h f _ r.bn r.drift⟩

lemma Weights.velocities (k : Multiple (target g S) (pos g b) (δ (pos g b))) :
    δ (g U)∈target g S ∧ δ (g UV.V)∈target g S := by
  obtain ⟨y,m,l⟩ := k
  rw [acc_u h f r.bn r.accel l,acc_v h f r.bn r.accel l]
  exact ⟨(target g S).sub_mem ((target g S).mul_mem m (new_u _ _))
      ((target g S).mul_mem (r.cross g) (old g r.force₁)),
    (target g S).sub_mem ((target g S).mul_mem m (new_v _ _))
      ((target g S).mul_mem (r.cross g) (old g r.force₂))⟩

lemma Weights.control (k : Multiple (target g S) (pos g b) (δ (pos g b)))
    (p : ∀ x∈S, δ (pos g x)∈target g S)
    (l : Multiple (target g S) (pos g t) (δ (pos g t))) : Control S t g δ :=
  ⟨p,(r.velocities h f k).1,(r.velocities h f k).2,l⟩

end
end Three.Charted
