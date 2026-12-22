import DoubleImpulse

/-! The six quadratics for the actual terminal velocities are separated
by their imaginary root heights alone. -/
namespace Three.DoubleBands
noncomputable section
open RealPhase Outward Outward.Example ExitPlane ImpulseSieve ExitSpinPlane Set Filter Topology
local notation "d" => RealPhase.dist
variable {b : Point}

structure Bands (b : Point) : Prop where
  x : d b .x ∈ Icc 29.875 30.125
  y : d b .y ∈ Icc 58.18 58.44
  z : d b .z ∈ Icc 49.875 50.125

theorem bands {I : Set ℝ} {z : ℝ → State} (c : m.Motion I z) (init : z 0 = (q,v))
    (ray : Ici 0 ⊆ I) (lim : Tendsto (fun t => (z t).2) atTop (𝓝 b)) : Bands b := by
  have x : d v .x = 30 := by
    norm_num [RealPhase.dist,v,at_x,pack,dot3]
    rw [show (900:ℝ)=30^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have y : d v .y ∈ Icc 58.30 58.32 := by
    constructor
    · apply Real.le_sqrt_of_sq_le
      norm_num [v,at_y,pack,dot3]
    rw [RealPhase.dist,Real.sqrt_le_iff]
    norm_num [v,at_y,pack,dot3]
  have z' : d v .z = 50 := by
    norm_num [RealPhase.dist,v,at_z,at_x,at_y,pack,dot3]
    rw [show (2500:ℝ)=50^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have g (e) := abs_le.mp (DoubleImpulse.speed_error c init ray lim e)
  constructor
  · constructor <;> linarith only [g .x,x]
  · constructor <;> linarith only [g .y,y.1,y.2]
  constructor <;> linarith only [g .z,z']

lemma box {e : Edge} {a c : ℝ} (h : d b e ∈ Icc a c) (p : 0<a) :
    speed b e ∈ Icc (a^2) (c^2) ∧ invCube b e ∈ Icc ((c⁻¹)^3) ((a⁻¹)^3) := by
  have u := p.trans_le h.1
  have w := u.trans_le h.2
  rw [show speed b e = d b e ^ 2 from (Real.sq_sqrt (RealPhase.sq_nonneg _)).symm]
  exact ⟨⟨pow_le_pow_left₀ p.le h.1 _,pow_le_pow_left₀ u.le h.2 _⟩,
    ⟨pow_le_pow_left₀ (by positivity) (inv_anti₀ u h.2) _,
     pow_le_pow_left₀ (by positivity) (inv_anti₀ p h.1) _⟩⟩

def height (b : Point) (e : Edge) := torque m b e/speed b e

structure Bounds (b : Point) : Prop where
  tx : torque m b .x ∈ Ioo (-0.0000092) (-0.0000085)
  ty : torque m b .y ∈ Ioo (-0.0000296) (-0.0000285)
  tz : torque m b .z ∈ Ioo 0.000063 0.0000651
  hx : height b .x ∈ Ioo (-0.0000000103) (-0.0000000094)
  hy : height b .y ∈ Ioo (-0.0000000088) (-0.0000000083)
  hz : height b .z ∈ Ioo 0.0000000250 0.0000000262

theorem Bands.bounds (h : Bands b) : Bounds b := by
  obtain ⟨x,u⟩ := box h.x (by norm_num)
  obtain ⟨y,w⟩ := box h.y (by norm_num)
  obtain ⟨z,r⟩ := box h.z (by norm_num)
  have px : 0 < speed b .x := by linarith only [x.1]
  have py : 0 < speed b .y := by linarith only [y.1]
  have pz : 0 < speed b .z := by linarith only [z.1]
  simp only [mem_Icc] at x y z u w r
  constructor <;> simp only [mem_Ioo,height,lt_div_iff₀ px,div_lt_iff₀ px,lt_div_iff₀ py,
    div_lt_iff₀ py,lt_div_iff₀ pz,div_lt_iff₀ pz,torque,m] <;>
    constructor <;> linarith only [x,y,z,u,w,r]

theorem Bands.scalene (h : Bands b) (o : pole b≠0) : Scalene b := by
  have x := (box h.x (by norm_num)).1
  have y := (box h.y (by norm_num)).1
  have z := (box h.z (by norm_num)).1
  refine ⟨o,fun i j a => ?_⟩
  cases i <;> cases j <;> first | contradiction | intro e; linarith only [e,x.1,x.2,y.1,y.2,z.1,z.2]

theorem Bounds.separated (h : Bounds b) (o : pole b≠0) :
    Function.Injective (fun p : Bool × Edge => |alt m b p.2| / (if p.1 then 2 else 1)) := by
  have l : len (pole b) ≠ 0 := (length_pos_iff _).mpr o
  have f (e) : |alt m b e| = |height b e| * |len (pole b)| := by
    rw [← abs_mul,alt,height]
    congr 1
    ring
  have x := h.hx
  have y := h.hy
  have z := h.hz
  simp only [mem_Ioo] at x y z
  have X := abs_of_neg (show height b .x < 0 by linarith)
  have Y := abs_of_neg (show height b .y < 0 by linarith)
  have Z := abs_of_pos (show 0 < height b .z by linarith)
  rintro ⟨i,e⟩ ⟨j,g⟩ eq
  dsimp only at eq
  rw [f,f,mul_div_right_comm,mul_div_right_comm (|height b g|)] at eq
  have a := mul_right_cancel₀ (abs_ne_zero.mpr l) eq
  cases i <;> cases j <;> cases e <;> cases g <;>
    first | rfl | simp only [X,Y,Z,Bool.false_eq_true,ite_true,ite_false] at a; linarith only [a,x,y,z]

end
end Three.DoubleBands
