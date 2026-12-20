import ScaleRayReadings

/-! Continuation of polynomial identities on a product of energy and angular momentum levels. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled
namespace Path
variable {ι : Type} [Fintype ι] {n : ℕ} {R : Path} {m : Data}
  {p : Snapshot} {s : ℝ} {f : ι → Sampled.Poly n} {w : Fin n → Snapshot}


/-- Continue a rationally varying identity on *independent* copies of the
joint energy and angular-momentum level, including distances and time. -/
theorem fiber {a : ℝ → ι → ℝ} (N : p.2.pair ≠ 0) (h : ∀ i, Regular (fun x => a x i))
    (u : ∀ᶠ x in atTop, Clocks.allValues (R.level p x m) (linear f (a x))) (hs : 0 < s) :
    Clocks.allValues (R.level p s m) (linear f (a s)) := by
  intro t w k
  let e := fun (x y : ℝ) (z : Fin n → ℝ) =>
    ∑ i, a x i * eval (R.inputs s t w x y z) (f i)
  have z : Formula e :=
    Formula.sum (u:=fun i x y z => a x i * eval (R.inputs s t w x y z) (f i))
      (fun i _ => (Formula.base (.left (h i))).mul (R.read s t w (f i)))
  have g : ∀ i, (w i).1.apart := fun i => (k i).1.1
  have c (x y : ℝ) (v : Fin n → ℝ) (j : 0 < x) (l : 0 < y) :
      e x y v = point t (fun i => R.atScale x s (w i) y (v i)) (linear f (a x)) := by
    simp only [e, R.inputs_eq s t w g j l v, point, linear, map_sum,map_mul,eval_C]
  have mlt : e s (R.d s)⁻¹ 0 = 0 := by
    apply specialize (fun i => R.slope_coeff m s (w i))
      (fun i => R.room_coeff m p s (w i)) (R.split m p s w N g) hs
      (inv_pos.mpr (R.hd s hs)) (fun i => R.room_zero hs (k i)) z
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y b
    filter_upwards [u,eventually_gt_atTop (0:ℝ)] with x H j
    intro v d
    rw [c x y v j b]
    exact H _ _ (fun i => R.fits hs (k i) j b (d i))
  rw [c _ _ _ hs (inv_pos.mpr (R.hd s hs))] at mlt
  simpa only [Pi.zero_apply,R.target hs] using mlt

end Path

end
end Three.ScaleRay
