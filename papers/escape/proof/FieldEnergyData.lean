import ScaleScalarExamples
import FixedEnergyFinal

/-! All unscaled kinetic and potential terms belong to the scalar input field. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem entries (b : ScaleScalar.Mass K m) (w : ∀ i, v i ∈ K) :
    (∀ i, (m.body v).a i ∈ K) ∧ (∀ i, (m.body v).b i ∈ K) ∧
      ∀ i, (m.body v).c i ∈ K := by
  have hx (i) : edgeAt v .x i ∈ K := by rw [at_x];exact w _
  have hy (i) : edgeAt v .y i ∈ K := by rw [at_y];exact w _
  have r := inv_mem (add_mem (add_mem b.first b.second) b.third)
  have a (i) : (m.body v).a i ∈ K :=
    neg_mem (mul_mem r (add_mem (mul_mem (add_mem b.second b.third) (hx i))
      (mul_mem b.third (hy i))))
  have t (i) : (m.body v).b i ∈ K := add_mem (a i) (hx i)
  exact ⟨a,t,fun i => add_mem (t i) (hy i)⟩

theorem square {w : V ℝ} (a : ∀ i, w i ∈ K) : w ⋆₃ w ∈ K :=
  add_mem (add_mem (mul_mem (a _) (a _)) (mul_mem (a _) (a _))) (mul_mem (a _) (a _))

theorem kinetic (b : ScaleScalar.Mass K m) (u : Geometry K q v) :
    ScaleFamily.kinetic m (q,v) ∈ K := by
  obtain ⟨a,d,y⟩ := entries b u.velocities
  exact mul_mem (inv_mem (show (2:ℝ) ∈ K by simp))
    (add_mem (add_mem (mul_mem b.first (square a)) (mul_mem b.second (square d)))
      (mul_mem b.third (square y)))

theorem potential (b : ScaleScalar.Mass K m) (u : Geometry K q v) :
    ScaleFamily.potential m (q,v) ∈ K := by
  change m.potential (m.body q) ∈ K
  rw [Data.potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,m.body_pair]
  exact add_mem (add_mem (div_mem (mul_mem (mul_mem b.gravity b.first) b.second) (u.lengths .x))
    (div_mem (mul_mem (mul_mem b.gravity b.second) b.third) (u.lengths .y)))
    (div_mem (mul_mem (mul_mem b.gravity b.first) b.third) (u.lengths .z))

theorem algebraic (a : x ∈ K) : IsAlgebraic K x :=
  isAlgebraic_algebraMap (⟨x,a⟩ : K)

end
end Three.FieldEnergy
