module

public import ThreeBody.SpatialStageInput

/-! # Including translation of the center of mass in the error budget -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

def rounded (p : Enclosures.Point) (k : ℕ) : Search.Point :=
  ![approx p.x.data p.x.readable k,approx p.y.data p.y.readable k,
    approx p.z.data p.z.readable k]

lemma rounded_coord (p : Enclosures.Point) (k : ℕ) (i : Fin 3) :
    |(vec p - Search.point (rounded p k)) i| ≤ (noise k:ℝ) := by
  fin_cases i
  · exact p.x.rep.accurate _ _
  · exact p.y.rep.accurate _ _
  · exact p.z.rep.accurate _ _

theorem rounded_error (p : Enclosures.Point) (k : ℕ) :
    ‖vec p - Search.point (rounded p k)‖ ≤ 2 * (noise k:ℝ) := by
  let v := vec p - Search.point (rounded p k)
  have h (i : Fin 3) : (v i)^2 ≤ (noise k:ℝ)^2 :=
    sq_le_sq.mpr ((rounded_coord p k i).trans (le_abs_self _))
  have hd := noise_pos k
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  rw [norm3]
  change (v 0)^2 + (v 1)^2 + (v 2)^2 ≤ _
  nlinarith [h 0,h 1,h 2]

lemma precision_exists {ε : ℚ} (h : 0 < ε) : ∃ k, 4*noise k < ε := by
  have ht : Tendsto (fun k => 4 * (noise k:ℝ)) atTop (𝓝 0) := by
    simpa using noise_limit.const_mul 4
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε by exact_mod_cast h))).exists
  refine ⟨k,?_⟩
  exact_mod_cast (show 4*(noise k:ℝ) < (ε:ℝ) from hk)

def driftBits (ε : ℚ) : ℕ :=
  if h : 0 < ε then Nat.find (precision_exists h) else 0

def restore (v : Enclosures.Point) (ε : ℚ) (y : Positions) : Positions :=
  let d := rounded v (driftBits ε)
  (y.1+d,y.2.1+d,y.2.2+d)

lemma point_add (x y : Search.Point) :
    Search.point (x+y) = Search.point x + Search.point y := by
  ext i
  change ((x i+y i:ℚ):ℝ) = (x i:ℝ)+(y i:ℝ)
  rw [Rat.cast_add]

lemma drift_error {ε : ℚ} (he : 0 < ε) (v : Enclosures.Point) (q : Positions) :
    ‖shiftBy (vec v) (realize q) - realize (restore v ε q)‖ < (ε:ℝ)/2 := by
  let c := Search.point (rounded v (driftBits ε))
  have heq : realize (restore v ε q) = shiftBy c (realize q) := by
    simp only [realize,restore,point_add]
    rfl
  rw [heq,shiftBy,shiftBy,add_sub_add_left_eq_sub]
  have hd : diag (vec v) - diag c = diag (vec v - c) := rfl
  rw [hd,diag,Prod.norm_def,Prod.norm_def,max_self,max_self]
  have h : 4*noise (driftBits ε) < ε := by
    rw [driftBits,dite_eq_left he]
    exact Nat.find_spec (precision_exists he)
  have hr : (4:ℝ)*(noise (driftBits ε):ℝ) < ε := by exact_mod_cast h
  exact (rounded_error v _).trans_lt (by linarith only [hr])

end ThreeBody.Space.Enclosures
