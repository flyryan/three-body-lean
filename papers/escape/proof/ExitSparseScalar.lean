import ExitWitnessFinal

/-! Consecutive exponents can hide a change of ratio at any specified first date. -/
namespace Three.ExitSparse
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {i j : Edge} {r R : ℝ → ℝ} {a b₀ : ℝ} {n : ℕ}


def score (r R : ℝ → ℝ) (n : ℕ) (t : ℝ) := (r t/R t)^n/R t

lemma exceeds (pt : 0<r s) (ps : 0<R s) (ps' : 0<R t)
    (e : r s/R s < r t/R t) (k : ℕ) :
    ∃ n : ℕ, k<n ∧ score r R n s < score r R n t := by
  have c := (one_lt_div (div_pos pt ps)).mpr e
  obtain ⟨n,h,d⟩:= ((tendsto_pow_atTop_atTop_of_one_lt c).eventually
    (eventually_gt_atTop (R t/R s)) |>.and (eventually_gt_atTop k)).exists
  rw [div_pow] at h
  refine ⟨n,d,?_⟩
  rw [score,score,div_lt_div_iff₀ ps ps']
  rw [div_lt_div_iff₀ ps (pow_pos (div_pos pt ps) n)] at h
  rwa [mul_comm (R t)] at h

lemma crossing (c : ContinuousOn r (Ici s)) (d : ContinuousOn R (Ici s))
    (p : ∀ t≥s, 0<r t) (q : ∀ t≥s,0<R t) (a : Tendsto (fun t=>r t/R t) atTop (𝓝 b₀))
    (b : Tendsto R atTop atTop) (st : s<t) (e : r s/R s < r t/R t) (k : ℕ) :
    ∃ n : ℕ,k<n ∧ ∃ z>t,score r R n z=score r R n s := by
  obtain ⟨n,h,u⟩:=exceeds (p s le_rfl) (q s le_rfl) (q t st.le) e k
  have f : Tendsto (score r R n) atTop (𝓝 0) := (a.pow n).div_atTop b
  have i : 0 < score r R n s := div_pos (pow_pos (div_pos (p _ le_rfl) (q _ le_rfl)) _) (q _ le_rfl)
  obtain ⟨z,j,l⟩:=( (eventually_gt_atTop t).and (f.eventually (Iio_mem_nhds i)) ).exists
  have nn : ∀ x∈Ici s,R x ≠ 0:=fun x hx=>(q x hx).ne'
  have con : ContinuousOn (score r R n) (Ici s) := ((c.div d nn).pow n).div d nn
  obtain ⟨x,v,w⟩:=intermediate_value_Icc' j.le (con.mono (fun _ i=>st.le.trans i.1))
    (show score r R n s∈Icc (score r R n z) (score r R n t) from ⟨le_of_lt l,u.le⟩)
  refine ⟨n,h,x,lt_of_le_of_ne v.1 ?_,w⟩
  rintro rfl
  exact u.ne w.symm

end
end Three.ExitSparse
