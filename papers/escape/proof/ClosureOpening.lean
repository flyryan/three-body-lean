import ClosureBilinear

/-! Open a collinear pair in its supporting plane. A pure rotation supplies the matching velocity correction. -/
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


def opening (n : V ℝ) (x : Point) := pack 0 (n ×₃ Ruler.x x)

lemma opening_flat (n : V ℝ) (x : Point) : Flat n (opening n x) :=
  ⟨dot_zero _,(dot_comm _ _).trans (cross_dot_l _ _)⟩

lemma opening_cross (k : Ruler.x x ×₃ Ruler.y x=0) (l : Flat n x) (a : ℝ) :
    Ruler.x (x+a • opening n x) ×₃ Ruler.y (x+a • opening n x)=
      a • (Ruler.x x ⋆₃ Ruler.x x) • n := by
  change (Ruler.x x+a • (0 : V ℝ)) ×₃ (Ruler.y x+a • (n ×₃ Ruler.x x))=_
  rw [smul_zero,add_zero,cross_sum,k,zero_add,cross_scaled,double_cross,
    dot_comm (Ruler.x x) n,l.1,zero_smul,sub_zero]

lemma no_quadratic (m : Data) (n : V ℝ) (k : Ruler.x x≠0) (b : Ruler.x x ×₃ Ruler.y x=0) :
    angular m (opening n x) (rotor n x)=0 := by
  obtain ⟨c,v⟩ := tilt_real k b
  let p := n ×₃ Ruler.x x
  have i : Ruler.y (rotor n x)=c • p := by
    change n ×₃ Ruler.y x=_
    rw [v,cross_scaled]
  have l : Ruler.x (rotor n x)=p := rfl
  have o : Ruler.x (opening n x)=0 := rfl
  have j : Ruler.y (opening n x)=p := rfl
  rw [angular,Sphere.spin,Ruler.rot,l,i,o,j,zero_cross,zero_add,cross_sum,
    cross_scaled,cross_self]
  simp

end
end Three.Closure
