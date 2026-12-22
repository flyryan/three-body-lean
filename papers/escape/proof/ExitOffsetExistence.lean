import ExitNormalFinal

/-! Choose units so that the desired offset is small in the local chart. -/
namespace Three.ExitOffset
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set ExitNormal
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


lemma choose (m : Data) (a : Apart v) (b : Point) :
    ∃ g d H, Scales m g d 1 ∧ Sol m g v (d⁻¹ • b) H := by
  obtain ⟨w,h⟩:=TailChart.solve m (free_zero a)
  have c : Continuous (fun g : ℝ=>(g,v,(g/m.G) • b)) :=
    continuous_id.prodMk (continuous_const.prodMk
      ((continuous_id.div_const m.G).smul continuous_const))
  have l : Tendsto (fun g : ℝ=>(g,v,(g/m.G) • b)) (𝓝[>] 0) (𝓝 (0,v,(0:Point))) := by
    simpa only [zero_div,zero_smul] using c.continuousWithinAt (s:=Set.Ioi 0) (x:=0) |>.tendsto
  have pos : ∀ᶠ g in 𝓝[>] (0:ℝ),0<g := self_mem_nhdsWithin
  obtain ⟨k,r,u⟩ := (pos.and (l.eventually h.solutions)).exists
  refine ⟨k,m.G/k,w (k,v,(k/m.G) • b),⟨div_pos m.hG r,one_pos,?_⟩,?_⟩
  · rw [one_pow,mul_one,mul_div_cancel₀ _ r.ne']
  · rwa [inv_div]

def normal (v x : Point) := x - ExitMirror.turn (pole v) x

lemma normal_zero_iff : normal v b=0 ↔ ExitMirror.turn (pole v) b=b :=
  sub_eq_zero.trans eq_comm

lemma scale (v : Point) (d : ℝ) (x : Point) : normal v (d • x)=d • normal v x := by
  rw [normal,map_smul,normal,smul_sub]

lemma vanishes (v : Point) : normal v v=0 := normal_zero_iff.mpr (ExitNormal.fixed v)

lemma force_zero (m : Data) (v : Point) : normal v (A m v)=0 := by
  rw [normal_zero_iff,ExitMirror.force,ExitNormal.fixed]

end
end Three.ExitOffset
