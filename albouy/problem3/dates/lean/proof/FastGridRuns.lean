import FastGridPair

/-! The derivative rule at a common parameter gives analytic dependence of every readout. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}


variable {x : ℝ → Block n}

theorem sample (h : m.CartesianMotion I p v) (a : ∀ t ∈ I, (p t,v t) ∈ S) (s : ℝ)
    (c : Fin n → ℝ) : Runs m S c (Sampled.times I s c) (Sampled.readings p v s c) where
  stays := fun _ j i => a _ (j i)
  valid := fun _ j i => ⟨h.apart _ (j i),h.center _ (j i),h.velocity _ (j i)⟩
  phase := by
    intro t b i f
    have w := h.project.chain (b i) f
    have y : HasDerivAt (fun r => s+c i*r) (c i) t := by
      simpa using ((hasDerivAt_id' t).const_mul (c i)).const_add s
    rw [mul_comm]
    exact w.comp t y

theorem Runs.analytic (h : Runs m S c I x) (o : IsOpen I) (f : Code n) :
    AnalyticOnNhd ℝ (fun t => value (x t) f) I := by
  let u := fun i : Sampled.Var n => slope m c (X i)
  let y := fun t => Sampled.mark 0 (x t)
  have j : FastAnalytic.Runs u I y := by
    intro t b i
    have l := (slopes m c (X i)).deriv h b
    simpa only [value,Sampled.point,eval_X] using l
  exact FastAnalytic.polynomial j o f

theorem Runs.timed (h : Runs m S c I x) (o : IsOpen I) (f : Code n) :
    AnalyticOnNhd ℝ (fun t => Sampled.point t (x t) f) I := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [Sampled.point,eval_C]; exact analyticOnNhd_const
  | add f g a b => simp only [map_add]; exact a.add b
  | mul_X f i a =>
    simp only [map_mul]
    apply a.mul
    rcases i with _|⟨i,j⟩
    · intro t _
      simp only [Sampled.point,eval_X]
      exact analyticAt_id
    · have q := h.analytic o (X (some (i,j)))
      simp only [Sampled.point,value,eval_X] at *
      exact q

def Full (S : Set Snapshot) (I : Set ℝ) (x : ℝ → Block n) :=
  ∀ f : Code n, (∀ t ∈ I, Sampled.point t (x t) f = 0) →
    ∀ t r, On S r → Sampled.point t r f = 0

def Covers (S : Set Snapshot) (I : Set ℝ) (x : ℝ → Block n) :=
  ∀ f : Code n, (∀ t ∈ I, value (x t) f = 0) → Vanishes S f

theorem Full.covers (h : Full S I x) : Covers S I x := by
  intro f b r j
  rw [←erase_at 0]
  exact h _ (fun t k => (erase_at t _ f).trans (b t k)) _ r j

end
end Three.FastGrid
