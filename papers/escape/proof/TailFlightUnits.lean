import TailFlightPhysical

/-! Translation back to the given masses, gravitational constant and time direction. -/
namespace Three.TailFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart Filter Topology Set
variable {m : Data} {a b : Point} {k T σ d ν : ℝ} {H : Track}

structure Scales (m : Data) (k d ν : ℝ) : Prop where
  distance : 0 < d
  speed : 0 < ν
  coupling : m.G = k*d*ν^2

def factor (σ d ν : ℝ) := σ * ν / d

def times (σ d ν : ℝ) := {t : ℝ | -3 < factor σ d ν * t}

def run (m : Data) (k : ℝ) (a b : Point) (H : Track) (σ d ν t : ℝ) : State :=
  (d • pos m k a b H (factor σ d ν*t), (σ*ν) • vel m k a H (factor σ d ν*t))

theorem times_open (σ d ν : ℝ) : IsOpen (times σ d ν) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem connected (σ d ν : ℝ) : IsPreconnected (times σ d ν) := by
  have l : IsLinearMap ℝ (fun t : ℝ => factor σ d ν * t) := by
    constructor
    · exact mul_add _
    · intro x y; simp only [smul_eq_mul]; ring
  exact (convex_halfSpace_gt l (-3)).isPreconnected

theorem straight (s : σ^2=1) (ν d t : ℝ) :
    factor σ d ν * (σ*t) = (ν/d)*t := by
  rw [factor, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have h : σ*ν*(σ*t)=ν*t := by linear_combination ν*t*s
  rw [h]

theorem Scales.ray (e : Scales m k d ν) (s : σ^2=1) : EndShift.ray σ (times σ d ν) := by
  intro t ht
  change -3 < factor σ d ν * (σ*t)
  rw [straight s]
  exact lt_of_lt_of_le (by norm_num : (-3:ℝ)<0)
    (mul_nonneg (div_pos e.speed e.distance).le ht)

theorem Scales.force (e : Scales m k d ν) (s : σ^2=1) (z : Point) :
    (σ*ν) • (factor σ d ν • (k • A m z)) = m.G • A m (d • z) := by
  rw [positive m e.distance,smul_smul,smul_smul,smul_smul]
  have n := e.distance.ne'
  congr 1
  rw [factor,e.coupling]
  field_simp
  linear_combination k*ν^2*s

theorem drift (m : Data) {x : Point} (j : Apart x) (v : Point) :
    m.drift (x,v) = (v,m.G • A m x) := by
  have g : Apart (m.body x).pair := by rw [m.body_pair]; exact j
  have t := m.actual_force ((m.body x).admissible.mp g) v
  rw [physical, m.body_pair] at t
  exact Prod.ext rfl t

theorem ordinary (u : Sol m k a b H) (e : Scales m k d ν) (s : σ^2=1) :
    m.Motion (times σ d ν) (run m k a b H σ d ν) := by
  have ok {t : ℝ} (h : t ∈ times σ d ν) :
      Apart (d • pos m k a b H (factor σ d ν*t)) :=
    apart_smul e.distance.ne' (apart u h)
  refine ⟨times_open _ _ _, connected _ _ _, fun _ h => ok h, ?_⟩
  intro t h
  have x := (hasDerivAt_id' t).const_mul (factor σ d ν)
  rw [mul_one] at x
  change -3 < factor σ d ν * t at h
  have g := ((first m k a b H (T:=factor σ d ν * t) h).scomp_of_eq t x rfl).const_smul d
  have l := ((second u h).scomp_of_eq t x rfl).const_smul (σ*ν)
  have f : d * factor σ d ν = σ*ν := mul_div_cancel₀ _ e.distance.ne'
  rw [smul_smul, f] at g
  rw [e.force s] at l
  rw [show run m k a b H σ d ν t =
    (d • pos m k a b H (factor σ d ν*t), (σ*ν) • vel m k a H (factor σ d ν*t)) from rfl,
    drift m (ok h)]
  exact g.prodMk l

end
end Three.TailFlight
