import ExitSparseLengths

/-! The support can be chosen after an arbitrarily late change of ratio. -/
namespace Three.ExitSparse
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {i j : Edge} {r R : ℝ → ℝ} {a b₀ : ℝ} {n : ℕ}


open MvPolynomial

def binomial (i j : Edge) (n : ℕ) (a : ℝ) : MvPolynomial Edge ℝ :=
  X i^n - C a * X j^(n+1)

lemma nontrivial (h : i≠j) (n : ℕ) (a : ℝ) : binomial i j n a≠0 := by
  intro e
  have b := congrArg (eval (fun k=>if k=i then (1:ℝ) else 0)) e
  simp [binomial, h.symm] at b

def linearTest (i j : Edge) (a : ℝ) : MvPolynomial Edge ℝ := X i - C a * X j

lemma separates (h : i≠j) (a : ℝ) : linearTest i j a ≠ 0 := by
  intro e
  have b := congrArg (eval (fun k=>if k=i then (1:ℝ) else 0)) e
  simp [linearTest,h.symm] at b

lemma order (c : Newton m I p u) (j₀ : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : s∈I) (d : i≠j) (T : ℝ) :
    ∃ t, T<t ∧ s<t ∧ read p i s/read p j s≠read p i t/read p j t := by
  let a := read p i s/read p j s
  obtain ⟨R,w⟩ := (ExitLength.future c j₀ h l (separates d a) e).bddAbove
  obtain ⟨t,ht,hs,hr⟩ := ((eventually_gt_atTop T).and
    ((eventually_gt_atTop s).and (eventually_gt_atTop R))).exists
  refine ⟨t,ht,hs,fun z=>hr.not_ge (w ?_)⟩
  refine ⟨hs.le,?_⟩
  have k : a * read p j t = read p i t :=
    (eq_div_iff ((values c j₀ e j).2 t hs.le).ne').mp z
  change eval (ExitLength.readings (p t)) (linearTest i j a) = 0
  simp only [linearTest,map_sub,map_mul,eval_X,eval_C,sub_eq_zero]
  exact k.symm

end
end Three.ExitSparse
