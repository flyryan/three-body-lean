import MixedReadSmooth

/-! Comparison of two launch readings with no size bound on the unscaled second rates. -/
namespace Three.MixedRead
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow 
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


def point (Q Z : ℝ → Point) (t : ℝ) : State := (Q t,t • Z t)

def candidate (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v) (Q Z : ℝ → Point) :=
  ∀ᶠ t in towards, B.value (a.W (OpenReading.test m g v Q Z t)).2 = B.value v

lemma measured (p : Apart v) (k : Ahead v x) (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v)
    (u : Tendsto (point Q Z) towards (𝓝 (x,0))) (r : candidate a g B Q Z) :
    ∀ᶠ t in towards, signal a g B (t,point Q Z t) = t * B.linear (Z t) := by
  have j := (input_smooth p k m g).continuousAt.tendsto.comp (vanishes.prodMk_nhds u)
  rw [input_zero] at j
  filter_upwards [j.eventually (OpenPortal.rate_eq a g),r,self_mem_nhdsWithin] with t y e l
  have w : signal a g B (t,Q t,t • Z t) = B.linear (t • Z t) :=
    read a g B (show 0<t from l).ne' (y t rfl) e
  rw [map_smul,smul_eq_mul] at w
  exact w

def predicted (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v) (b : Point) :=
  fderiv ℝ (MixedLimit.time (signal a g B)) (0,x,0) (0,b,0)

theorem compare (p : Apart v) (k : Ahead v x) (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v)
    (u : Tendsto (point Q Z) towards (𝓝 (x,0)))
    (w : Tendsto (point P R) towards (𝓝 (x,0)))
    (i : Tendsto (fun t => t⁻¹ • (point Q Z t - point P R t)) towards (𝓝 (b,0)))
    (r : candidate a g B Q Z) (l : candidate a g B P R) :
    Tendsto (fun t => B.linear (Z t - R t) / t) towards (𝓝 (predicted a g B b)) := by
  apply (MixedLimit.comparison (smooth p k a g B) (zero k a g B) u w i).congr'
  filter_upwards [measured p k a g B u r,measured p k a g B w l,
    self_mem_nhdsWithin] with t j e d
  have m₀ : t ≠ 0 := (show 0<t from d).ne'
  rw [j,e,map_sub]
  field_simp

end
end Three.MixedRead
