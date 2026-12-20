import CurveClassify

/-! A quadratic family. Restricting to a positive two-dimensional subspace proves real irreducibility. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def bowl : Normals := X 0^2+X 1^2-X 2^2

lemma value (n : V ℝ) : eval n bowl=n 0^2+n 1^2-n 2^2 := by simp [bowl]

lemma homogeneous : bowl.IsHomogeneous 2 := by
  have s (i : Fin 3) : (X i^2 : Normals).IsHomogeneous 2 := by
    rw [sq]
    exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  exact ((s 0).add (s 1)).sub (s 2)

def east : V ℝ := ![1,0,0]
def north : V ℝ := ![0,1,0]
def up : V ℝ := ![0,0,1]

lemma disk : testDisc bowl east north 1 := by
  norm_num [testDisc,value,east,north,bowl]

lemma unit {G : Normals} (n : G≠0) (d : G.totalDegree=0) : IsUnit G := by
  have e := totalDegree_eq_zero_iff_eq_C.mp d
  have z : G.coeff 0≠0 := by intro k;exact n (by rw [e,k,map_zero])
  rw [e]
  exact (isUnit_iff_ne_zero.mpr z).map C

theorem bowl_prime : Prime bowl := by
  have z : bowl≠0 := by
    intro e
    have g := disk.2.2.1
    rw [e,map_zero] at g
    exact zero_ne_one g
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨fun u => ?_,?_⟩
  · have b := disk.2.1
    exact (u.map (eval 0)).ne_zero b
  intro f g e
  have ne := e.symm.trans_ne z
  have nf := left_ne_zero_of_mul ne
  have ng := right_ne_zero_of_mul ne
  have d := homogeneous.totalDegree_le
  rw [e,totalDegree_mul_of_isDomain nf ng] at d
  by_cases a : f.totalDegree=0
  · exact Or.inl (unit nf a)
  by_cases b : g.totalDegree=0
  · exact Or.inr (unit ng b)
  have j := disk
  rw [e] at j
  exact False.elim (nonsplit (fun x => by nlinarith [sq_nonneg x])
    (show f.totalDegree≤1 by omega) (show g.totalDegree≤1 by omega) j)

end
end Three.Curve
