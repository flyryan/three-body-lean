import LineRatesFinal

/-! A zero shape determinant gives one directed ratio for positions and velocities -/
namespace Three.LineShape
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Ruler Axial
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {ℓ : V ℝ}


lemma pair (g : Mix E) (v : V E) {a b : V E} {z t : E}
    (l : g.L a = z • v) (k : g.R a b = (t*z) • v) :
    b = ((g.c+g.b*t)/g.a) • a := by
  have p := g.right a b
  have q := g.left a
  rw [l,k,smul_smul,smul_smul,←add_smul] at p
  rw [l,smul_smul] at q
  rw [←p,←q,smul_smul,←mul_assoc _ g.a z,div_mul_cancel₀ _ g.na,add_mul,mul_assoc]

lemma ratio_at [LinearOrder E] (d : LineAxis.Frame m h φ F g f σ)
    (k : LineAxis.change g φ = 0) :
    ∃ t : E, y (φ ∘ position) = t • x (φ ∘ position) ∧
      y (φ ∘ velocity) = t • x (φ ∘ velocity) := by
  have e : LineAxis.left g φ ≠ 0 := by
    intro p
    have u : Fibre.first φ = 0 := by
      have z : g.a • Jacobi.X g φ = Fibre.first φ := g.left _
      rw [d.pos_vectors.1,p,zero_smul,smul_zero] at z
      exact z.symm
    have b : φ (rootVar .x) * φ (rootVar .x) = Fibre.first φ ⋆₃ Fibre.first φ :=
      Place.base2 φ .x
    rw [u,zero_dot] at b
    exact mul_ne_zero (Place.radius φ .x) (Place.radius φ .x) b
  let t := LineAxis.right g φ / LineAxis.left g φ
  have p : LineAxis.right g φ = t * LineAxis.left g φ := (div_mul_cancel₀ _ e).symm
  have v : LineAxis.rate g φ = t * LineAxis.speed g φ := by
    unfold t
    rw [div_mul_eq_mul_div,eq_div_iff e,mul_comm]
    exact sub_eq_zero.mp k
  exact ⟨_,pair g _ d.pos_vectors.1 (d.pos_vectors.2.trans (congrArg (· • LineAxis.n φ) p)),
    pair g _ d.vel_vectors.1 (d.vel_vectors.2.trans (congrArg (· • LineAxis.n φ) v))⟩

end
end Three.LineShape
