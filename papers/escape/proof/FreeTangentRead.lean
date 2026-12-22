import FreeTangentDifferentiate

/-! The zero-coupling chart derivative is a continuous-path moment. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


def position (a : Point) (h : Track) (t : ℝ) :=
  (2*Real.log (1/2)) • a + (2:ℝ) • (P h t - (4:ℝ) • M h t)

def momentum (σ : ℝ) (a : Point) (h : Track) (t : ℝ) :=
  (-σ) • (t^2 • a + (2:ℝ) • M h t)

def tangent (m : Data) (σ : ℝ) (p z : State) (t : ℝ) : State :=
  let a := jac m (top σ p) (top σ z)
  let h := changeField m σ p z
  (position a h t, momentum σ a h t)

theorem first_value (m : Data) (σ : ℝ) (p : State) :
    first m σ p =
      (position (A m (top σ p)) (field m σ p) (1/2),
       momentum σ (A m (top σ p)) (field m σ p) (1/2)) := rfl

theorem first_rate {f : ℝ → State} (m : Data) (s : σ^2=1)
    (g : Clear (f 0)) (e : HasDerivAt f z 0) :
    HasDerivAt (fun t => first m σ (f t)) (tangent m σ (f 0) z (1/2)) 0 := by
  have a := vary m (top_rate σ e) (g.free s).away
  have h := field_rate m s g e
  have u := varyP h half
  have v := varyM h half
  have b := (a.const_smul (2*Real.log (1/2))).add ((u.sub (v.const_smul (4:ℝ))).const_smul (2:ℝ))
  have i := ((a.const_smul ((1/2:ℝ)^2)).add (v.const_smul (2:ℝ))).const_smul (-σ)
  exact b.prodMk i

theorem tangent_eq (m : Data) (s : σ^2=1) (g : Clear p) (z : State) :
    fderiv ℝ (first m σ) p z=tangent m σ p z (1/2) := by
  let f : ℝ → State := fun t => p+t • z
  have h : f 0=p := by simp [f]
  have e : HasDerivAt f z 0 := travel p z
  have b : Clear (f 0) := by rwa [h]
  have u := (first_at m s b).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 e
  have d := first_rate m s b e
  rw [h] at u d
  exact u.unique d

theorem P_zero (h : Track) : P h 0=0 := funext fun i => area_zero (h i)
theorem M_zero (h : Track) : M h 0=0 := funext fun i => moment_zero (h i)

theorem momentum_zero (σ : ℝ) (a : Point) (h : Track) : momentum σ a h 0=0 := by
  simp [momentum,M_zero]

theorem position_zero (h : Track) : position 0 h 0=0 := by simp [position,P_zero,M_zero]

end
end Three.FreeTangent
