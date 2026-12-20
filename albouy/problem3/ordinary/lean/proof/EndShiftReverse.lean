import EndShiftPair

/-! Reversing the offset does not require an inverse trajectory map. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

def shear (b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1,x.2+b*x.1)

lemma shift_sample (t s b : ℝ) :
    shear b (LogShear.sample t s)=LogShear.sample t (s+b) := by
  ext <;> simp [shear,LogShear.sample,LogShear.slope]
  ring

lemma shift_formula {F : ℝ → ℝ → ℝ} (a : represented F) (b : ℝ) :
    represented (fun s t => F (s+b) t) := by
  obtain ⟨i,H,k,y⟩ := a
  have p : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) 0 := analyticAt_fst
  have q : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2) 0 := analyticAt_snd
  have j : AnalyticAt ℝ (shear b) 0 := p.prod (q.add (analyticAt_const.mul p))
  have l : AnalyticAt ℝ H (shear b 0) := by
    rw [show shear b 0=0 by ext <;> simp [shear]]
    exact k
  refine ⟨i,fun x => H (shear b x),l.comp j,fun s => ?_⟩
  filter_upwards [y (s+b)] with t h
  rw [shift_sample,h]

theorem pair.symm (a : pair b f g) : pair (-b) g f := by
  obtain ⟨F,j,k⟩ := a
  refine ⟨fun s t => F (s+b) t,shift_formula j b,?_⟩
  filter_upwards [k] with t r
  simpa only [zero_add,neg_add_cancel] using And.intro r.2 r.1

end
end Three.EndShift
