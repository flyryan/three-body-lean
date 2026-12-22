import ExitSparseOrder

/-! Two distinct dates matching one genuine binomial need not detect a law. -/
namespace Three.ExitSparse
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {i j : Edge} {r R : ℝ → ℝ} {a b₀ : ℝ} {n : ℕ}


open MvPolynomial

lemma score_iff (q : 0 < read p j t) :
    eval (ExitLength.readings (p t)) (binomial i j n a)=0 ↔
      score (read p i) (read p j) n t = a := by
  simp only [binomial,map_sub,map_mul,map_pow,eval_C,eval_X,sub_eq_zero]
  change (read p i t)^n=a*(read p j t)^(n+1) ↔
    (read p i t / read p j t)^n / read p j t = a
  rw [div_pow,div_eq_iff q.ne',div_eq_iff (pow_pos q n).ne',pow_succ,←mul_assoc]
  rw [mul_right_comm a (read p j t)]

def agree (p : ℝ → Triple) (s t : ℝ) (i j : Edge) (k : ℕ) :=
    ∃ n : ℕ,k<n ∧ ∃ a : ℝ,0<a ∧ binomial i j n a≠0 ∧
    eval (ExitLength.readings (p s)) (binomial i j n a)=0 ∧
    eval (ExitLength.readings (p t)) (binomial i j n a)=0

lemma again (c : Newton m I p u) (j₀ : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : s∈I) (d : i≠j) (st : s<t)
    (r : read p i s/read p j s < read p i t/read p j t) (k : ℕ) :
    ∃ z>t, agree p s z i j k := by
  obtain ⟨cr,a⟩:=values c j₀ e i
  obtain ⟨cs,b⟩:=values c j₀ e j
  obtain ⟨q,w⟩:=bounds h.apart l i j
  obtain ⟨n,f,z,g,o⟩:=crossing cr cs a b q w st r k
  have v₀ := b s le_rfl
  exact ⟨z,g,n,f,score (read p i) (read p j) n s,div_pos (pow_pos (div_pos (a s le_rfl) v₀) _) v₀,
    nontrivial d n _,(score_iff v₀).mpr rfl,(score_iff (b z (st.trans g).le)).mpr o⟩

end
end Three.ExitSparse
