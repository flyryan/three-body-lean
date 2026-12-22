import KeplerScaleTransform

/-! An ordinary motion through the scaled launch gives an ordinary motion through the original one. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


def timesAt (a : ℝ) (I : Set ℝ) := {t : ℝ | a^3*t∈I}
def backQ (a : ℝ) (Q : ℝ → Triple) (t : ℝ) := times3 ((a⁻¹)^2) (Q (a^3*t))
def backV (a : ℝ) (V : ℝ → Triple) (t : ℝ) := times3 a (V (a^3*t))

theorem acceleration_scale (m : Data) (Q : Triple) (k : 0<a) :
    m.acceleration (times3 ((a⁻¹)^2) Q) = times3 (a^4) (m.acceleration Q) := by
  have t : (m.acceleration (times3 ((a⁻¹)^2) Q)).pair =
      (times3 (a^4) (m.acceleration Q)).pair := by
    rw [pair_scale,PathForce.physical,PathForce.physical,pair_scale,
      PathForce.positive m (show 0<(a⁻¹)^2 by positivity),smul_comm]
    rw [show (((a⁻¹)^2)⁻¹)^2=a^4 by rw [←inv_pow,inv_inv];ring]
  rw [←m.centered_body (m.centered_force _),t,
    m.centered_body (center (m.centered_force Q) _)]

theorem rate {W : Triple} (u : TripleRate Q W (a*t)) (b : ℝ) :
    TripleRate (fun r => times3 b (Q (a*r))) (times3 (b*a) W) t := by
  have d := (hasDerivAt_id' t).const_mul a
  rw [mul_one] at d
  have h (f : ℝ → ℝ) {w : ℝ} (g : HasDerivAt f w (a*t)) :
      HasDerivAt (fun r => b * f (a*r)) (b*a*w) t := by
    have l := (g.scomp_of_eq t d rfl).const_mul b
    rw [smul_eq_mul,←mul_assoc] at l
    exact l
  exact ⟨fun i => h _ (u.a i),fun i => h _ (u.b i),fun i => h _ (u.c i)⟩

theorem motion (k : 0<a) (d : m.CartesianMotion I Q V) :
    m.CartesianMotion (timesAt a I) (backQ a Q) (backV a V) := by
  have o : IsOpen (timesAt a I) :=
    d.op.preimage (show Continuous (fun t : ℝ => a^3*t) by fun_prop)
  have u : IsPreconnected (timesAt a I) := by
    apply Convex.isPreconnected
    intro x i y j c b d₁ d₂ e
    have t := d.interval.convex (show a^3*x ∈ I from i) (show a^3*y ∈ I from j) d₁ d₂ e
    change a^3*(c • x+b • y) ∈ I
    rw [show a^3*(c • x+b • y) = c • (a^3*x)+b • (a^3*y) by simp only [smul_eq_mul];ring]
    exact t
  refine ⟨o,u,fun _ h => apart (d.apart _ h) (by positivity),
    fun _ h => center (d.center _ h) _,fun _ h => center (d.velocity _ h) _,?_,?_⟩
  · intro t h
    have b := rate (t:=t) (a:=a^3) (d.first _ h) ((a⁻¹)^2)
    rw [show (a⁻¹)^2*a^3=a by field_simp] at b
    exact b
  intro t h
  have b := rate (t:=t) (a:=a^3) (d.second _ h) a
  rw [show a*a^3=a^4 by ring,← acceleration_scale m _ k] at b
  exact b

end
end Three.KeplerScale
