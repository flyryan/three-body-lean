import ClosureContinuity

/-! Converted back to physical states, the adjusted points are genuine triangles in their prescribed plane. -/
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


def adjust (m : Data) (h : ℝ) (x u : Point) : State := (factor m h x u • x,u)

lemma rescale_cross (x : Point) (a : ℝ) : Ruler.x (a • x) ×₃ Ruler.y (a • x)=
    a • a • (Ruler.x x ×₃ Ruler.y x) := by
  change (a • Ruler.x x) ×₃ (a • Ruler.y x)=_
  rw [scaled_cross,cross_scaled]

lemma pack_apart (m : Data) (v : Ruler.x x ×₃ Ruler.y x≠0) : (m.body x).apart := by
  apply Curve.apart
  change Ruler.x (m.body x).pair ×₃ Ruler.y (m.body x).pair≠0
  rw [m.body_pair]
  exact v

lemma adjust_member (v : Ruler.x x ×₃ Ruler.y x≠0) (s : angular m x u=0)
    (i : Flat n x) (j : Flat n u) (b : 0<kin m u-h) :
    m.restore (adjust m h x u)∈flat m h n ∧ area (m.restore (adjust m h x u))≠0 := by
  have g := (m.body x).admissible.mpr (pack_apart m v)
  rw [m.body_pair] at g
  let a := factor m h x u
  have k : a≠0 := (div_pos (pot_pos m g) b).ne'
  have l : Ruler.x (a • x) ×₃ Ruler.y (a • x)≠0 := by
    rw [rescale_cross]
    exact smul_ne_zero k (smul_ne_zero k v)
  let q := m.body (a • x)
  let p := m.body u
  have qx : q.pair=a • x := m.body_pair _
  have pu : p.pair=u := m.body_pair _
  have z : m.Centered q := m.body_centered (a • x)
  have w : (q,p)∈m.shell h 0 := by
    refine ⟨⟨pack_apart m l,z,m.body_centered _⟩,exact_energy g b,?_⟩
    change m.angular q p=0
    apply smul_right_injective (V ℝ) m.mass_pos.ne'
    change m.mass • m.angular q p=m.mass • (0:V ℝ)
    rw [←absoluteSpin m z,qx,pu,smul_zero]
    change angular m (a • x) u=0
    rw [left_scale,s,smul_zero]
  change (q,p)∈flat m h n ∧ area (q,p)≠0
  refine ⟨⟨w,flat_iff.mpr ?_⟩,?_⟩
  · change Flat n q.pair ∧ Flat n p.pair
    rw [qx,pu]
    exact ⟨flat_scale i a,j⟩
  change Ruler.x q.pair ×₃ Ruler.y q.pair≠0
  rw [qx]
  exact l

end
end Three.Closure
