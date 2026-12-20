import ScaleScalarFamily

/-! A universal guarantee at any positive speed factor transcendental over the physical data and clocks. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}

theorem exact_at (b : Mass K m) (g : Geometry K q v) (e : Eligible m (q,v))
    (a : ∀ i, c i ∈ K) (j : ∀ i, 0 < c i) (o : StrictMono c)
    (h : 0 < x) (d : Transcendental K x) :
    Path.speed.Exact m (m.restore (q,v)) c x := by
  intro p y
  rw [←split p] at y ⊢
  exact combination b g e a j o h d _ (fun _ => word_mem K _) _ y

/-- The polynomial's real coefficients need not belong to the field of the data. -/
theorem independent (b : Mass K m) (g : Geometry K q v) (e : Eligible m (q,v))
    (h : 0 < x) (d : Transcendental K x)
    (a : ∀ i, c i ∈ K) (j : ∀ i, 0 < c i) (o : StrictMono c)
    (p : Sampled.Poly n) : arc m q (x • v) c p := by
  apply ScaleField.motion
  have t := exact_at b g e a j o h d p
  rw [Path.level,ScaleField.base] at t
  exact t

theorem trace (b : Mass K m) (g : Geometry K q v) (e : Eligible m (q,v))
    (h : 0 < x) (d : Transcendental K x) : ScaleFinish.Single m q (x • v) :=
  ScaleFinish.single (independent b g e h d (c:=ScaleFinish.once) (fun _ => one_mem K)
    (fun _ => one_pos) (fun i j e => by have := Subsingleton.elim i j; omega))

end
end Three.ScaleScalar
