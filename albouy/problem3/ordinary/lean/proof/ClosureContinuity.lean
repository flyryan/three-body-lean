import ClosureEnergy

/-! The denominator of the energy correction stays strictly positive at every regular state. -/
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


lemma kin_eq (m : Data) (u : Point) : kin m u=Ruler.sumK m u/(2*m.mass) := by
  have e := Ruler.kinetic_all m (m.body u)
  have z := m.body_centered u
  unfold Centered at z
  rw [m.body_pair,z,zero_dot,sub_zero] at e
  rw [e,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero m.mass_pos.ne')]
  rfl

lemma kin_cont (m : Data) : Continuous (kin m) := by
  have d : Continuous (Ruler.sumK m) := by
    unfold Ruler.sumK Ruler.x Ruler.y dot3
    simp only [Function.comp_apply,Pi.add_apply]
    fun_prop
  simp_rw [show kin m=fun u => Ruler.sumK m u/(2*m.mass) from funext (kin_eq m)]
  exact d.div_const _

lemma pot_cont (m : Data) (k : Apart x) (z : Point) :
    ContinuousAt (fun a : ℝ => pot m (x+a • z)) 0 := by
  have n (i : Edge) : RealPhase.dist (x+(0:ℝ) • z) i≠0 := by rw [zero_smul,add_zero];exact k i
  simp only [pot,Place.energy_q]
  exact ((continuousAt_const.div (Place.open_length x z .x) (n _)).add
      (continuousAt_const.div (Place.open_length x z .y) (n _))).add
      (continuousAt_const.div (Place.open_length x z .z) (n _))

lemma positive (j : r∈m.shell h 0) (y : Point) :
    0<kin m (r.2.pair+(0:ℝ) • y)-h := by
  rw [zero_smul,add_zero,on_level j]
  exact pot_pos m (r.1.admissible.mpr j.1.1)

lemma continuous_kin (m : Data) (h : ℝ) (u y : Point) :
    ContinuousAt (fun a : ℝ => kin m (u+a • y)-h) 0 := by
  have f : Continuous (fun a : ℝ => u+a • y) := by fun_prop
  exact ((kin_cont m).comp f).continuousAt.sub continuousAt_const

end
end Three.Closure
