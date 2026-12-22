import OpenSecantFinal

/-! Extract one scalar even when the vector of second corrections is unbounded. -/
namespace Three.OpenReading
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane OpenSecant
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point} {w : Point}


def balance (v : Point) := speed v .x - speed v .y

def linear (v : Point) : Point →ₗ[ℝ] ℝ where
  toFun := difference v
  map_add' x y := by
    simp only [difference,cov,PathForce.edge_add,dot_add]
    ring
  map_smul' a x := by
    simp only [difference,cov,PathForce.edge_smul,dot_mul,RingHom.id_apply,smul_eq_mul]
    ring

lemma cont : Continuous balance :=
  (ExitVariation.length_cont .x).sub (ExitVariation.length_cont .y)

lemma zero : balance 0 = 0 := by
  simp [balance,ImpulseSieve.speed,ImpulseSieve.norm2,at_x,at_y,dot3]

lemma shift (v w : Point) (t : ℝ) :
    balance (v+t • w) = balance v + 2*t*linear v w + t^2*balance w := by
  change _ = _ + 2*t*difference v w + _
  simp only [balance,ImpulseSieve.speed,ImpulseSieve.norm2,difference,cov,PathForce.edge_add,
    PathForce.edge_smul,add_dot,dot_add,mul_dot,dot_mul,
    dot_comm (edgeAt w .x) (edgeAt v .x),dot_comm (edgeAt w .y) (edgeAt v .y)]
  ring

lemma exact_reading (a : t ≠ 0) (h : balance (v+t • w) = balance v)
    (b : w=t • (z-x)) :
    difference v z = difference v x - balance w/2 := by
  rw [shift] at h
  have k : linear v w = t*(linear v z-linear v x) := by
    rw [b,map_smul,map_sub,smul_eq_mul]
  rw [k] at h
  change linear v z = linear v x - _
  apply mul_left_cancel₀ (pow_ne_zero 2 a)
  linear_combination h/2

theorem extract {D : ℝ → Point}
    (u : Tendsto R towards (𝓝 0)) (e : Tendsto D towards (𝓝 x))
    (h : ∀ᶠ t in towards, balance (v+t • R t) = balance v ∧
      R t=t • (Z t-D t)) :
    Tendsto (fun t => difference v (Z t)) towards (𝓝 (difference v x)) := by
  have r := cont.continuousAt.tendsto.comp u
  rw [zero] at r
  have a := ((linear v).continuous_of_finiteDimensional.continuousAt.tendsto.comp e).sub
    (r.div_const 2)
  rw [zero_div,sub_zero] at a
  apply a.congr'
  filter_upwards [h,self_mem_nhdsWithin] with t k l
  exact (exact_reading (show 0 < t from l).ne' k.1 k.2).symm

end
end Three.OpenReading
