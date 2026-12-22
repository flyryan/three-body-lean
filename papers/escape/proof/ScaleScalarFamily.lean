import ScaleScalarOpening

/-! The exceptional pivots are independent of the real coefficients of the proposed relation. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled
open ScaleRay ScaleField
variable {q v : Point} {x : ℝ} {ι : Type} [Fintype ι]
variable {p : Sampled.Poly n}

theorem combination (b : Mass K m) (g : Geometry K q v) (e : ImpulseBridge.Eligible m (q,v))
    (a : ∀ i, c i ∈ K) (j : ∀ i, 0 < c i) (o : StrictMono c)
    (h : 0 < x) (d : Transcendental K x)
    (f : ι → Sampled.Poly n) (u : ∀ i, f i ∈ over K (Sampled.Var n)) (w : ι → ℝ)
    (y : holds m c (linear f w) (Path.speed.launch (m.restore (q,v)) x)) :
    Clocks.allValues (Path.speed.level (m.restore (q,v)) x m) (linear f w) := by
  have J := FreeRank.clear e
  have V := ScaleRay.placement m J
  have H : Apart q := by
    have l := (m.body q).admissible.mpr V.1
    rwa [m.body_pair] at l
  have r := jet b g H a f u
  have L := lifts_at h d r (fun k i => Path.speed.opening (m.restore (q,v)) V.1 _)
  obtain ⟨z,n,w',l,W,Z⟩ := L w ((holds_linear (Path.speed.valid V h) c f w).mp y)
  have U := ScaleRay.large Path.speed J (WeakRank.family e) j o
  have E : ∀ᶠ t in atTop, Clocks.allValues
      (Path.speed.level (m.restore (q,v)) t m) (linear f (w' t)) := by
    filter_upwards [U,eventually_gt_atTop (0:ℝ)] with t p k
    exact p _ ((holds_linear (Path.speed.valid V k) c f (w' t)).mpr (W t k))
  intro t v g
  have k := Path.fiber (ScaleRay.moving m J) l E h t v g
  rw [linear_eval,Z,dotProduct_smul,smul_eq_mul] at k
  rw [linear_eval]
  exact (mul_eq_zero.mp k).resolve_left n

def word (e : Sampled.Var n →₀ ℕ) : Sampled.Poly n :=
  e.prod fun i j => X i ^ j

theorem word_mem (K : Subfield ℝ) (e : Sampled.Var n →₀ ℕ) :
    word e ∈ over K (Sampled.Var n) :=
  (over K _).prod_mem (fun i _ => pow_mem (var_mem K i) _)

theorem split (f : Sampled.Poly n) :
    linear (fun i : f.support => word i.val) (fun i => f.coeff i.val) = f := by
  classical
  unfold linear
  refine (Finset.sum_coe_sort f.support (fun i => C (f.coeff i) * word i)).trans ?_
  simpa only [monomial_eq,word] using f.as_sum.symm

end
end Three.ScaleScalar
