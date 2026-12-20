import PathForceSecant

/-! Joint analyticity of the divided force, also at the zeros of the multiplier. -/
namespace Three.PathForce
noncomputable section
open RealPhase Filter Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {t : Y} {f g : Y → Band X} {w : Y → C(X,ℝ)} {x y : Band X} {r : C(X,ℝ)}

theorem square_at (u : AnalyticAt ℝ f t) (v : AnalyticAt ℝ g t) (z : AnalyticAt ℝ w t)
    (e : Edge) :
    AnalyticAt ℝ (fun s => shiftSq (f s) (g s) (w s) e) t := by
  have j (i) := ((side_at (move_at u v z) e i).add (side_at u e i)).mul (side_at v e i)
  exact ((j 0).add (j 1)).add (j 2)

theorem radial_at (u : AnalyticAt ℝ f t) (v : AnalyticAt ℝ g t) (z : AnalyticAt ℝ w t)
    (a : Safe (f t)) (b : Safe (move (f t) (g t) (w t))) (e : Edge) :
    AnalyticAt ℝ (fun s => radial (f s) (g s) (w s) e) t := by
  have n : ∀ s, (radius (move (f t) (g t) (w t)) e + radius (f t) e) s ≠ 0 :=
    fun s => (add_pos (rad_pos b e s) (rad_pos a e s)).ne'
  have w' := (rad_at (move_at u v z) b e).add (rad_at u a e)
  exact (square_at u v z e).mul ((ImplicitAnalytic.reciprocal n).comp_of_eq w' rfl)

theorem cube_at (u : AnalyticAt ℝ f t) (v : AnalyticAt ℝ g t) (z : AnalyticAt ℝ w t)
    (a : Safe (f t)) (b : Safe (move (f t) (g t) (w t))) (e : Edge) :
    AnalyticAt ℝ (fun s => shiftCube (f s) (g s) (w s) e) t := by
  have d := radial_at u v z a b e
  have i := invrad_at u a e
  have j := invrad_at (move_at u v z) b e
  exact ((d.neg.mul i).mul j).mul (((j.pow 2).add (j.mul i)).add (i.pow 2))

theorem secant_at (m : Data) (u : AnalyticAt ℝ f t) (v : AnalyticAt ℝ g t) (z : AnalyticAt ℝ w t)
    (a : Safe (f t)) (b : Safe (move (f t) (g t) (w t))) :
    AnalyticAt ℝ (fun s => secant m (f s) (g s) (w s)) t := by
  apply together_at
  intro e i
  exact (((invrad_at (move_at u v z) b e).pow 3).mul (side_at v e (axis i))).add
    ((cube_at u v z a b e).mul (side_at u e (axis i)))

omit [CompactSpace X] in
theorem value (m : Data) (a : Safe x) (b : Safe (move x y r)) (s : X) :
    A m (view x s + r s • view y s) =
      A m (view x s) + r s • view (secant m x y r) s := by
  rw [←view_move, ←force_value m b, identity m a b, view_move, force_value m a]

end
end Three.PathForce
