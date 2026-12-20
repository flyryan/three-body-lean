import FastMeshGrid

/-! An analytic nontrivial denominator allows the identity to pass through every intermediate zero. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b d x : ℝ} {f g : ℝ → ℝ}

/-- The denominator is not identically zero in any neighborhood. -/
def Active (a b : ℝ) (g : ℝ → ℝ) :=
  ∀ t ∈ Ioo a b, ∃ᶠ x in 𝓝 t, g x ≠ 0


theorem active (gA : AnalyticOnNhd ℝ g (Ioo a b))
    (nz : ∃ x ∈ Ioo a b, g x ≠ 0) : Active a b g := by
  obtain ⟨x,j,k⟩ := nz
  intro t i e
  exact k (gA.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => (0:ℝ)) analyticOnNhd_const isPreconnected_Ioo i
    (e.mono (fun _ u => not_ne_iff.mp u)) j)

def Step (a b d : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo a b, t + d ∈ Ioo a b → f (t+d)*g t = f t*g (t+d)

theorem Step.combine {e : ℝ} (u : Step a b d f g) (v : Step a b e f g)
    (p : 0 ≤ d) (q : 0 ≤ e) (fC : ContinuousOn f (Ioo a b))
    (gC : ContinuousOn g (Ioo a b)) (nz : Active a b g) : Step a b (d+e) f g := by
  intro t j k
  have i : t+d ∈ Ioo a b := ⟨by linarith [j.1],by linarith [k.2]⟩
  have l : t+d-d ∈ Ioo a b := by simpa using j
  have r : t+d+e ∈ Ioo a b := by rwa [add_assoc]
  have left : ContinuousAt (fun s => s-d) (t+d) := continuousAt_id.sub continuousAt_const
  have right : ContinuousAt (fun s => s+e) (t+d) := continuousAt_id.add continuousAt_const
  have z : f (t+d+e)*g (t+d-d) = f (t+d-d)*g (t+d+e) := by
    by_contra h
    have bad := (((fC.continuousAt (isOpen_Ioo.mem_nhds r)).comp (f:=fun s => s+e) right).mul
      ((gC.continuousAt (isOpen_Ioo.mem_nhds l)).comp (f:=fun s => s-d) left)).sub
      (((fC.continuousAt (isOpen_Ioo.mem_nhds l)).comp (f:=fun s => s-d) left).mul
       ((gC.continuousAt (isOpen_Ioo.mem_nhds r)).comp (f:=fun s => s+e) right))
    have bad' := bad.eventually_ne (sub_ne_zero.mpr h)
    apply nz _ i
    filter_upwards [bad',isOpen_Ioo.mem_nhds i,
      left.eventually (isOpen_Ioo.mem_nhds l),
      right.eventually (isOpen_Ioo.mem_nhds r)] with s neq c y w h'
    have a' := u _ y (by simpa using c)
    rw [sub_add_cancel] at a'
    have b' := v _ c w
    exact neq (mul_right_cancel₀ h' (by
      simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply,zero_mul]
      linear_combination (g (s-d))*b' + (g (s+e))*a'))
  simpa only [add_sub_cancel_right,add_assoc] using z

theorem Step.repeat (u : Step a b d f g)
    (p : 0 ≤ d) (fC : ContinuousOn f (Ioo a b))
    (gC : ContinuousOn g (Ioo a b)) (nz : Active a b g) (n : ℕ) :
    Step a b (n*d) f g := by
  induction n with
  | zero => intro t i j; simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.combine u (by positivity) p fC gC nz

end
end Three.FastMesh
