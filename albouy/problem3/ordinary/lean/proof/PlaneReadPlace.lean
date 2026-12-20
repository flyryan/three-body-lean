import PlaneReadAvoid

/-! The momentum construction gives true physical states in any compatible prescribed plane. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


lemma feasible (m : Data) (h : ℝ) (a : compatible n ℓ) (A : Axes n) :
    ∃ t : ℝ, Accept m h ℓ (t • A.i) A.j 0 0 := by
  obtain ⟨c,u⟩ := tilt_real a.1 a.2
  have i : A.i ⋆₃ ℓ = 0 := by rw [u,dot_mul,A.il,mul_zero]
  have j : A.j ⋆₃ ℓ = 0 := by rw [u,dot_mul,A.jl,mul_zero]
  have b : ℓ ≠ 0 → (A.i ×₃ A.j) ⋆₃ ℓ ≠ 0 := by
    intro l
    have v : c ≠ 0 := fun y => l (by rw [u,y,zero_smul])
    rw [u,dot_mul]
    exact mul_ne_zero v (A.basis a.1)
  exact Frame.feasible m h ⟨A.i,A.j,A.hi,A.hj,A.ij,i,j,b⟩

lemma place {x y : V ℝ} {a b : ℝ} (l : compatible n ℓ)
    (u : At m h ℓ x y a b r) (i : x ⋆₃ n = 0) (j : y ⋆₃ n = 0) : r ∈ slice m h ℓ n := by
  refine ⟨u.shell,?_⟩
  by_cases v : ℓ = 0
  · subst ℓ
    have g : area r ≠ 0 := by
      intro b
      apply u.area
      rw [area2,map_dot,read_area u.shell.1,b,zero_dot]
    have q : area r ×₃ n = 0 := by
      rw [cross_flip,←read_area u.shell.1,normalXY,map_cross,u.rx,u.ry,double_cross,
        dot_comm n,dot_comm n,i,j,zero_smul,zero_smul,sub_zero,neg_zero]
    obtain ⟨c,z⟩ := tilt_real g q
    rw [z]
    exact SpanSpace.scaled (ZeroPlane.normal u.shell) c
  obtain ⟨c,z⟩ := tilt_real l.1 l.2
  have d := u.planar (by rw [z,dot_mul,i,mul_zero]) (by rw [z,dot_mul,j,mul_zero])
  obtain ⟨e,f⟩ := tilt_real v (show ℓ ×₃ n = 0 by rw [cross_flip,l.2,neg_zero])
  rw [f]
  exact SpanSpace.scaled d e

end
end Three.PlaneRead
