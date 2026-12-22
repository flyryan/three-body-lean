import ExitUniformFinal

/-! Open scalene velocity condition. -/
namespace Three.ExitEntry
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State}


theorem near (a : Scalene v) : ∀ᶠ w in 𝓝 v,Scalene w := by
  let _ : Fintype Edge := ⟨{.x,.y,.z},by intro e; cases e <;> simp⟩
  have p : ContinuousAt ImpulseSieve.pole v := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [ImpulseSieve.pole,cross,at_x,at_y] <;> fun_prop
  have d (i j : Edge) : ∀ᶠ w in 𝓝 v,i≠j→ImpulseSieve.speed w i≠ImpulseSieve.speed w j := by
    by_cases h : i=j
    · exact Eventually.of_forall fun _ e=>(e h).elim
    exact (((ExitVariation.length_cont i).continuousAt.ne_iff_eventually_ne
      (ExitVariation.length_cont j).continuousAt).mp (a.unequal i j h)).mono fun _ u _=>u
  have e:=eventually_all.mpr fun i=>eventually_all.mpr fun j=>d i j
  exact ((p.eventually_ne a.open_area).and e).mono fun _ h=>⟨h.1,h.2⟩

def point (v : Point) : State := ((4:ℝ) • v,v)

lemma half_clear (a : Scalene v) :
    TailChart.Free (top 1 (point v)) (base 1 (point v)) := by
  simpa [point,base,top] using free_zero a.apart

end
end Three.ExitEntry
