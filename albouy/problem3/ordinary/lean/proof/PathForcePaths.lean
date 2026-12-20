import PathForceNewton

/-! Compact families of relative states and their positive distance functions. -/
namespace Three.PathForce
noncomputable section
open RealPhase Filter Topology
variable {X : Type} [TopologicalSpace X]

abbrev Band (X : Type) [TopologicalSpace X] := Idx → C(X,ℝ)

def view (x : Band X) (s : X) : Point := fun i => x i s

def promote (q : Point) : Band X := fun i => q i • (1 : C(X,ℝ))

def move (x y : Band X) (r : C(X,ℝ)) : Band X := fun i => x i + r * y i

def side (x : Band X) : Edge → V C(X,ℝ)
  | .x => fun i => x (.inl i)
  | .y => fun i => x (.inr i)
  | .z => fun i => x (.inl i) + x (.inr i)

def lengthSq (x : Band X) (e : Edge) : C(X,ℝ) := side x e ⋆₃ side x e

def radius (x : Band X) (e : Edge) := ImplicitAnalytic.sq (lengthSq x e)

def Safe (x : Band X) := ∀ s, Apart (view x s)

theorem view_promote (q : Point) (s : X) : view (promote q) s = q := by
  funext i
  simp [view,promote]

theorem view_move (x y : Band X) (r : C(X,ℝ)) (s : X) :
    view (move x y r) s = view x s + r s • view y s := by
  funext i
  rfl

theorem side_value (x : Band X) (e : Edge) (s : X) (i : Fin 3) :
    side x e i s = edgeAt (view x s) e i := by
  cases e <;> simp [side, at_z, at_x, at_y, view]

theorem sq_value (x : Band X) (e : Edge) (s : X) :
    lengthSq x e s = edgeAt (view x s) e ⋆₃ edgeAt (view x s) e := by
  simp only [lengthSq, dot3, ContinuousMap.add_apply, ContinuousMap.mul_apply, side_value]

theorem radius_value (x : Band X) (e : Edge) (s : X) :
    radius x e s = dist (view x s) e := by
  change Real.sqrt (lengthSq x e s) = _
  rw [sq_value]
  rfl

theorem safe_iff (x : Band X) : Safe x ↔ ∀ e s, 0 < lengthSq x e s := by
  constructor
  · intro h e s
    rw [sq_value, ←square_at, ←dist_sq]
    exact mul_self_pos.mpr (h s e)
  · intro h s e
    rw [←radius_value]
    exact (Real.sqrt_pos.mpr (h e s)).ne'

theorem safe_promote {q : Point} (h : Apart q) : Safe (promote q : Band X) := by
  intro s
  rw [view_promote]
  exact h

theorem rad_pos {x : Band X} (h : Safe x) (e : Edge) (s : X) : 0 < radius x e s :=
  Real.sqrt_pos.mpr ((safe_iff x).mp h e s)

section
variable [CompactSpace X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y : Y} {f g : Y → Band X} {w : Y → C(X,ℝ)}

theorem coord {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Y → I → E} (h : AnalyticAt ℝ F y) (i : I) :
    AnalyticAt ℝ (fun t => F t i) y :=
  ((show (I → E) →L[ℝ] E from ContinuousLinearMap.proj i).analyticAt _).comp h

theorem build {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Y → I → E} (h : ∀ i, AnalyticAt ℝ (fun t => F t i) y) :
    AnalyticAt ℝ F y :=
  AnalyticAt.pi (f:=fun i t => F t i) h

theorem observe (h : AnalyticAt ℝ f y) (s : X) :
    AnalyticAt ℝ (fun t => view (f t) s) y := by
  apply build
  intro i
  exact ((ContinuousMap.evalCLM (M:=ℝ) ℝ s).analyticAt _).comp (coord h i)

theorem promote_at {p : Y → Point} (h : AnalyticAt ℝ p y) :
    AnalyticAt ℝ (fun t => (promote (p t) : Band X)) y := by
  apply build
  intro i
  have k : AnalyticAt ℝ (fun _ : Y => (1 : C(X,ℝ))) y := analyticAt_const
  exact (coord h i).smul k

theorem move_at (h : AnalyticAt ℝ f y) (k : AnalyticAt ℝ g y) (t : AnalyticAt ℝ w y) :
    AnalyticAt ℝ (fun z => move (f z) (g z) (w z)) y := by
  apply build
  intro i
  exact (coord h i).add (t.mul (coord k i))

theorem side_at (h : AnalyticAt ℝ f y) (e : Edge) (i : Fin 3) :
    AnalyticAt ℝ (fun t => side (f t) e i) y := by
  cases e
  · exact coord h (.inl i)
  · exact coord h (.inr i)
  · exact (coord h (.inl i)).add (coord h (.inr i))

theorem sq_at (h : AnalyticAt ℝ f y) (e : Edge) :
    AnalyticAt ℝ (fun t => lengthSq (f t) e) y := by
  have k (i) := (side_at h e i).mul (side_at h e i)
  exact ((k 0).add (k 1)).add (k 2)

theorem rad_at (h : AnalyticAt ℝ f y) (s : Safe (f y)) (e : Edge) :
    AnalyticAt ℝ (fun t => radius (f t) e) y :=
  (ImplicitAnalytic.sqrt ((safe_iff _).mp s e)).comp_of_eq (sq_at h e) rfl

theorem safe_open {x : Band X} (h : Safe x) : ∀ᶠ u in 𝓝 x, Safe u := by
  have t (e : Edge) : ∀ᶠ u in 𝓝 x, ∀ s, 0 < lengthSq u e s :=
    (sq_at analyticAt_id e).continuousAt.eventually
      (ImplicitAnalytic.pos_open ((safe_iff _).mp h e))
  filter_upwards [t .x,t .y,t .z] with q a b c
  apply (safe_iff q).mpr
  rintro (_|_|_)
  · exact a
  · exact b
  · exact c

end

end
end Three.PathForce
