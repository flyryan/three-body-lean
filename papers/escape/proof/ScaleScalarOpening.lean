import ScaleScalarLifts

/-! Physical values at launch are polynomials in the speed with coefficients in the input field. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled
open ScaleRay ScaleField
variable {q v : Point} {x : ℝ} {ι : Type} [Fintype ι]
variable {p : Sampled.Poly n}

/-- Distances are listed separately for a base field not closed under square roots. -/
structure Geometry (K : Subfield ℝ) (q v : Point) : Prop where
  positions : ∀ i, q i ∈ K
  velocities : ∀ i, v i ∈ K
  lengths : ∀ e, RealPhase.dist q e ∈ K

theorem Geometry.symbol (b : Geometry K q v) (m : Data) (a : Apart q)
    (j : Sampled.Var n) :
    Track K (fun x => mark 0 (fun _ => m.restore (q,x • v)) j) := by
  suffices g : Track K (fun x => eval (x • v) (fixed q n j)) from
    g.change fun _ _ => ScaleField.represents m a _ j
  rcases j with _|⟨i,k⟩
  · simp only [fixed,map_zero]
    exact .constant (zero_mem K)
  rcases k with i|i|i|i
  · simp only [fixed,eval_C]
    exact .constant (b.positions _)
  · simp only [fixed,eval_X,Pi.smul_apply,smul_eq_mul]
    exact (Track.param K).mul (.constant (b.velocities _))
  · simp only [fixed,eval_C]
    exact .constant (b.lengths _)
  · simp only [fixed,eval_C]
    exact .constant (inv_mem (b.lengths _))

theorem Geometry.initial (b : Geometry K q v) (m : Data) (a : Apart q)
    (h : p ∈ over K (Sampled.Var n)) :
    Track K (fun x => point 0 (fun _ => m.restore (q,x • v)) p) := by
  refine over_induction h (A:=fun g =>
    Track K (fun x => point 0 (fun _ => m.restore (q,x • v)) g)) ?_ ?_ ?_ ?_ ?_
  · intro y u; simp only [point,eval_C];exact .constant u
  · intro j; simp only [point,eval_X];exact b.symbol m a j
  · intro _ _ _ _ u w; simp only [map_add];exact u.add w
  · intro _ _ u; simp only [map_neg];exact u.neg
  · intro _ _ _ _ u w; simp only [map_mul];exact u.mul w

theorem at_launch {f g : Sampled.Poly n} (j : same m c f g) (h : Apart q) (v : Point) :
    point 0 (fun _ => m.restore (q,v)) f = point 0 (fun _ => m.restore (q,v)) g := by
  have b : m.Valid (m.body q,m.body v) :=
    ⟨(m.body q).admissible.mp (by rwa [m.body_pair]),m.body_centered _,m.body_centered _⟩
  obtain ⟨I,Q,V,t,d,e,u⟩ := m.local_existence b
  have y := j u 0 0 (zero_mem t c)
  rw [origin,d,e] at y
  exact y

omit [Fintype ι] in
theorem jet (b : Mass K m) (g : Geometry K q v) (h : Apart q)
    (a : ∀ i, c i ∈ K) (f : ι → Sampled.Poly n)
    (u : ∀ i, f i ∈ over K (Sampled.Var n)) (j : ℕ) (i : ι) :
    Track K (fun x => Path.speed.matrix m (m.restore (q,v)) c f j x i) := by
  obtain ⟨G,w,e⟩ := iterates b a (u i) j
  refine (g.initial m h w).change ?_
  intro t _
  rw [Path.matrix,ScaleField.base]
  exact (at_launch e h _).symm

end
end Three.ScaleScalar
