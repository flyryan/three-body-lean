import ClosurePath

/-! Within any fixed plane, triangles are dense at fixed energy and zero angular momentum. -/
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


theorem approximate (b : n≠0) (s : r∈flat m h n) (l : area r=0) :
    ∃ z y : Point, Tendsto (path m h r z y) (𝓝[≠] (0:ℝ)) (𝓝 (relative r)) ∧
      ∀ᶠ a in 𝓝[≠] (0:ℝ), m.restore (path m h r z y a)∈flat m h n ∧
        area (m.restore (path m h r z y a))≠0 := by
  have f := flat_iff.mp s.2
  have k := Ruler.x_ne s.1.1
  have d : Ruler.x r.1.pair ×₃ Ruler.y r.1.pair=0 := l
  obtain ⟨y,j,u,e⟩ := correction m b f.1 f.2 k d
  have v : angular m r.1.pair r.2.pair=0 := (levelSpin s.1).trans (smul_zero _)
  refine ⟨opening n r.1.pair,y,path_limit s.1 _ _,?_⟩
  have g := continuousAt_const.eventually_lt (continuous_kin m h r.2.pair y) (positive s.1 y)
  have p : ∀ᶠ a in 𝓝[≠] (0:ℝ), a≠0 := self_mem_nhdsWithin
  filter_upwards [p,g.filter_mono nhdsWithin_le_nhds] with a t w
  exact adjust_member (open_triangle b k f.1 d t) (angular_line v u e a)
    (flat_add f.1 (opening_flat _ _) a) (flat_add f.2 j a) w

theorem density (b : n≠0) (s : r∈flat m h n) : limit (flat m h n) r := by
  by_cases k : area r=0
  · obtain ⟨z,y,g,i⟩ := approximate b s k
    exact mem_closure_of_tendsto g (i.mono fun a u => ⟨_,u,m.rel_restore _⟩)
  exact itself s k

end
end Three.Closure
