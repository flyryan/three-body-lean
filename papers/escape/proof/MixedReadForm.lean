import MixedLimitFinal

/-! A quadratic terminal constraint gives an analytic scalar after division. -/
namespace Three.MixedRead
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow 
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} 


structure Test (v : Point) where
  value : Point → ℝ
  linear : Point →ₗ[ℝ] ℝ
  smooth : ∀ w, AnalyticAt ℝ value w
  shift : ∀ (t : ℝ) (w : Point),
    value (v+t • w) = value v + t * linear w + t^2 * value w

def input (m : Data) (v : Point) (g : ℝ) (p : Bundle) : Bundle :=
  (g*p.1,p.2.1,v+p.1 • (U m v g p.2.1+p.2.2))

def error (a : Portal m 1 (x,v)) (g : ℝ) (p : Bundle) :=
  corr a g (input m v g p) - U m v g p.2.1

def signal (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v) (p : Bundle) :=
  B.linear (error a g p) - p.1 * B.value (p.2.2 - error a g p)

lemma identity (B : Test v) (h : t ≠ 0)
    (k : B.value (v + t • (z-y)) = B.value v) :
    B.linear y - t * B.value (z-y) = B.linear z := by
  rw [B.shift,map_sub] at k
  apply mul_left_cancel₀ h
  linear_combination -k

lemma read (a : Portal m 1 (x,v)) (g : ℝ) (B : Test v)
    (u : t ≠ 0)
    (l : (a.W (input m v g (t,y,z))).2 =
      (input m v g (t,y,z)).2.2 - t • corr a g (input m v g (t,y,z)))
    (k : B.value (a.W (input m v g (t,y,z))).2 = B.value v) :
    signal a g B (t,y,z) = B.linear z := by
  apply identity B u
  rw [←k,l]
  congr 1
  change v + t • (z - (corr a g (input m v g (t,y,z)) - U m v g y)) =
    v + t • (U m v g y + z) - t • corr a g (input m v g (t,y,z))
  simp only [smul_add,smul_sub]
  abel

end
end Three.MixedRead
