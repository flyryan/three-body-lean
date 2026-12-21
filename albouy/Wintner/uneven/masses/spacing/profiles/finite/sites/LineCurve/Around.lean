module

public import LineCurve.Paths

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial
open Four Horizon Beam LineGuard


open Topology

/-- A genuine open rectangular window around (3,6). Its radius does not
depend on masses, gravity, launch data or the time of observation. -/
theorem window :
    ∃ ε:ℝ,0<ε ∧ ∀ (u v : ℝ),|u-3|<ε → |v-6|<ε →
      ∀ {m : Label→ℝ} {I : Set ℝ} {q w : ℝ → Four.Row Label ℝ} {U : Four.Row Label ℝ},
        Separate m I q w U → InOrder U u v → (∀ᶠ r in atTop,leanOn (q r)) →
        Plane I q := by
  obtain ⟨p,_,k,_,t,_,h⟩:=open_dense
  obtain ⟨r,b,c⟩:=Metric.mem_nhds_iff.mp (k.mem_nhds t)
  refine ⟨min r (1/2),lt_min b (by norm_num),?_⟩
  intro u v a d m I q w U s o f
  obtain ⟨au,bu⟩:=abs_lt.mp (lt_min_iff.mp a).2
  obtain ⟨av,bv⟩:=abs_lt.mp (lt_min_iff.mp d).2
  let G:LineChart.Frame:=⟨u,v,by linarith,by linarith⟩
  apply outside (G:=G) h (by change (2:ℝ)≤v-u;linarith) s o f
  apply c
  rw [Metric.mem_ball,dist_pi_lt_iff b]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact (lt_min_iff.mp a).1
  exact (lt_min_iff.mp d).1

end

end LineCurve
