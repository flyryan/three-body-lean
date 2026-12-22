import CycleLawFinal

/-! Neither all collinear nor all equilateral on the late tail. -/
namespace Three.CycleShape
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid ImpulseSieve CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma at_scale (b : Point) (x : ℝ) (e : Edge) :
    edgeAt (x • b) e=x • edgeAt b e := by
  have h : edgeAt (x • b) .x=x • edgeAt b .x := by
    funext j; simp only [at_x,Pi.smul_apply]
  have k : edgeAt (x • b) .y=x • edgeAt b .y := by
    funext j; simp only [at_y,Pi.smul_apply]
  cases e
  · exact h
  · exact k
  rw [at_z,at_z,h,k,smul_add]

lemma homogeneous (q : Triple) (x : ℝ) (e : Edge) :
    speed (x • q.pair) e=x^2 * (RealPhase.dist q.pair e)^2 := by
  rw [speed,norm2,at_scale,dot_mul,mul_dot,RealPhase.dist,
    Real.sq_sqrt (RealPhase.sq_nonneg _)]
  ring

lemma scaled (r : Snapshot) (x : ℝ) :
    pole (x • r.1.pair)=x^2 • RealPhase.Data.Restriction.area r := by
  rw [pole,at_scale,at_scale,r.1.ex,r.1.ey]
  funext i
  fin_cases i <;> simp [cross,RealPhase.Data.Restriction.area] <;> ring

lemma near (a : CycleTips.ordinary b) : ∀ᶠ v in 𝓝 b,CycleTips.ordinary v := by
  have c : ContinuousAt pole b := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [pole,cross,at_x,at_y] <;> fun_prop
  have h (i) := (ExitVariation.length_cont i).continuousAt (x:=b)
  rcases not_and_or.mp a.2 with s|s
  · filter_upwards [c.eventually_ne a.1,((h .x).ne_iff_eventually_ne (h .y)).mp s]
      with v p q
    exact ⟨p,fun e=>q e.1⟩
  filter_upwards [c.eventually_ne a.1,((h .y).ne_iff_eventually_ne (h .z)).mp s]
    with v p q
  exact ⟨p,fun e=>q e.2⟩

end
end Three.CycleShape
