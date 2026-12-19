import FrameStart

/-! The area and strict energy inequalities hold on an open set.
A polynomial that vanishes on a nonempty open parameter box is zero. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
open Filter Topology
section
variable {N : Type} [TopologicalSpace N] {z : N} {X Y : N → V ℝ} {a b : N → ℝ}
lemma cDot (u : ContinuousAt X z) (v : ContinuousAt Y z) :
    ContinuousAt (fun w => X w ⋆₃ Y w) z := by
  have x := continuousAt_pi.mp u
  have y := continuousAt_pi.mp v
  exact (((x 0).mul (y 0)).add ((x 1).mul (y 1))).add ((x 2).mul (y 2))

lemma cCross (u : ContinuousAt X z) (v : ContinuousAt Y z) :
    ContinuousAt (fun w => X w ×₃ Y w) z := by
  have x := continuousAt_pi.mp u
  have y := continuousAt_pi.mp v
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact ((x 1).mul (y 2)).sub ((x 2).mul (y 1))
  · exact ((x 2).mul (y 0)).sub ((x 0).mul (y 2))
  · exact ((x 0).mul (y 1)).sub ((x 1).mul (y 0))

lemma cScale (u : ContinuousAt a z) (v : ContinuousAt X z) :
    ContinuousAt (fun w => a w • X w) z := by
  exact continuousAt_pi.mpr fun i => u.mul (continuousAt_pi.mp v i)

lemma cCost (m : Data) (u : ContinuousAt X z) (v : ContinuousAt Y z) :
    ContinuousAt (fun w => m.cost (X w) (Y w)) z := by
  simp only [cost_form]
  exact (((continuousAt_const.mul (cDot u u)).sub (continuousAt_const.mul (cDot u v))).add
    (continuousAt_const.mul (cDot v v))).div continuousAt_const (by norm_num)

lemma nearby {m : Data} {h : ℝ} {ℓ : V ℝ}
    (u : ContinuousAt X z) (v : ContinuousAt Y z)
    (r : ContinuousAt a z) (s : ContinuousAt b z) (g : Accept m h ℓ (X z) (Y z) (a z) (b z)) :
    ∀ᶠ w in 𝓝 z, Accept m h ℓ (X w) (Y w) (a w) (b w) := by
  have c : ContinuousAt (fun _ : N => ℓ) z := continuousAt_const
  have x := cDot u u
  have y := cDot v v
  have e := cDot u v
  have d : ContinuousAt (fun w => det2 (X w) (Y w)) z := (x.mul y).sub (e.pow 2)
  have p : ContinuousAt (fun w => one ℓ (X w) (Y w) (a w) (b w)) z :=
    cScale (d.inv₀ g.area) (((cScale ((r.mul y).sub (s.mul e)) u).add
       (cScale ((s.mul x).sub (r.mul e)) v)).sub (cScale (cDot c v) (cCross u v)))
  have q := cScale (y.inv₀ (norm_positive g.ny).ne') (cCross (c.sub (cCross u p)) v)
  have t : ContinuousAt (fun w => h+m.G*m.m₁*m.m₂/len (X w)) z :=
     continuousAt_const.add (continuousAt_const.div x.sqrt ((length_pos_iff _).mpr g.nx))
  filter_upwards [d.eventually_ne g.area,(cCost m p q).eventually_lt t g.room] with w j k
  exact ⟨j,k⟩
end

open MvPolynomial
theorem independent {n : ℕ} {s : Set (Fin n → ℝ)} {z} (a : s∈𝓝 z)
    {f : MvPolynomial (Fin n) ℝ} (k : ∀ w∈s, eval w f=0) : f=0 := by
  obtain ⟨ε,b,r⟩ := Metric.mem_nhds_iff.mp a
  apply MvPolynomial.funext_set (fun i => Set.Ioo (z i-ε) (z i+ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro v hv
  rw [map_zero]
  apply k v
  apply r
  rw [Metric.mem_ball,dist_pi_lt_iff b]
  intro i
  obtain ⟨l,u⟩ := hv i (Set.mem_univ _)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩
end
end Three.RealPhase.Data.Frame
