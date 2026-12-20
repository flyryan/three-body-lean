import PoleChartRegular

/-! First-order variation of the speed and constancy around a limiting ellipse. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


variable {p} {z : State}

lemma square_change (k : z ∈ p.O) :
    HasDerivAt (fun s => p.speedSq (s,z)) (2*p.U (0,z)/p.ν/p.N z) 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ => p.U (t,z)) 0 :=
    (p.binding.analytic k).comp (f:=fun t => (t,z)) (analyticAt_id.prod analyticAt_const)
  have a := ((hasDerivAt_id' (0:ℝ)).mul h.differentiableAt.hasDerivAt).const_add (p.h-p.e z)
  have b := ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (p.tangent z ⋆₃ p.tangent z)
  convert! ((((a.const_mul 2).div_const p.ν).sub b).div_const (p.N z)) using 1
  norm_num

theorem asym (k : z ∈ p.O) :
    HasDerivAt (fun s => p.a (s,z)) (p.j z) 0 := by
  have h := (square_change k).sqrt (speedPos k).ne'
  change HasDerivAt _ (_ / (2*p.A z)) _ at h
  convert! h using 1
  unfold j
  ring

lemma conserved (k : z ∈ p.O) {u : State} (s : Same p.κ z u) :
    p.a (0,u) = p.a (0,z) ∧ p.j u = p.j z := by
  obtain ⟨e,n,_⟩ := stable k s
  have h : p.a (0,u) = p.a (0,z) := by
    rw [a,a,speed0,speed0,e,N,N,n]
  refine ⟨h,?_⟩
  simp only [j,U,A,leg0,N,n,h]

theorem turns (k : z ∈ p.O) :
    ∃ c : Cycle p.O (K p.κ) z, ∀ t, p.a (0,c.point t) = p.a (0,z) ∧ p.j (c.point t) = p.j z := by
  have s : energy p.κ z < 0 := neg_of_mul_neg_right k.2.2.1 p.μ_pos.le
  obtain ⟨c,t⟩ := cycle z p.κ_pos k.1 s (fun _ a => (stable k a).2.2)
  exact ⟨c,fun y => conserved k (t y)⟩
end Site

end
end Three.PoleChart
