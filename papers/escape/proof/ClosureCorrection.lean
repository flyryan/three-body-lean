import ClosureOpening

/-! One velocity correction works for every value of the opening parameter. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


lemma correction (m : Data) (b : n≠0) (i : Flat n x) (j : Flat n u)
    (k : Ruler.x x≠0) (l : Ruler.x x ×₃ Ruler.y x=0) :
    ∃ y : Point, Flat n y ∧ angular m (opening n x) y=0 ∧
      angular m (opening n x) u= -angular m x y := by
  have d : n ×₃ angular m (opening n x) u=0 :=
    flatSpin m _ (opening_flat _ _) j
  obtain ⟨c,g⟩ := tilt_real b d
  let w := Oval.weight m (RingHom.id ℝ) x x
  have h : w≠0 := (Oval.positive m _ (show x≠0 from fun a => k (by rw [a];rfl))).ne'
  refine ⟨(-c/w) • rotor n x,flat_scale (planar n x) _,?_,?_⟩
  · unfold angular
    rw [spinScale,show Sphere.spin m (RingHom.id ℝ) (opening n x) (rotor n x)=0 from
      no_quadratic m n k l,smul_zero]
  rw [g,angular,spinScale,rotorSpin _ _ i,smul_smul]
  change c • n= -((-c/w*w) • n)
  rw [div_mul_cancel₀ _ h,neg_smul,neg_neg]

lemma open_triangle (b : n≠0) (k : Ruler.x x≠0) (i : Flat n x)
    (l : Ruler.x x ×₃ Ruler.y x=0) (t : a≠0) :
    Ruler.x (x+a • opening n x) ×₃ Ruler.y (x+a • opening n x)≠0 := by
  rw [opening_cross l i]
  exact smul_ne_zero t (smul_ne_zero (norm_positive k).ne' b)

end
end Three.Closure
