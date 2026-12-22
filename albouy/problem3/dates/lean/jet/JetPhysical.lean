import JetImage

/-! The reading in slot j is the j-th physical time derivative, evaluated
at the observation date. In particular there is no factor from a rate. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology

def record (p : ℝ → Triple) (s : ℝ) : Values :=
  fun j => iteratedDeriv j.val (fun t => (p t).a 2) s

variable {I : Set ℝ} {p w : ℝ → Triple} {s : ℝ}

lemma reading_on (c : data.CartesianMotion I p w) (i : s ∈ I) :
    record p s = rows (p s,w s) := by
  have h (n : ℕ) (t : ℝ) (j : t ∈ I) :
      iteratedDeriv n (fun u => (p u).a 2) t =
        (1/6) * observe (relative (p t,w t)) (meter n) := by
    induction n generalizing t with
    | zero =>
      rw [iteratedDeriv_zero,meter,Function.iterate_zero_apply,
        sensor_read (Trace.valid c _ (Trace.holds j))]
      ring
    | succ n ih =>
      rw [iteratedDeriv_succ]
      have e : iteratedDeriv n (fun u => (p u).a 2) =ᶠ[𝓝 t]
          fun u => (1/6) * observe (relative (p u,w u)) (meter n) :=
        eventually_of_mem (c.op.mem_nhds j) ih
      rw [e.deriv_eq,show meter (n+1) = data.derivative (meter n) from
        Function.iterate_succ_apply' _ _ _]
      exact ((c.project.chain j (meter n)).const_mul (1/6)).deriv
  funext j
  rw [record,rows,scalar,map_mul,read_scalar (Trace.valid c _ (Trace.holds i))]
  exact h _ _ i

theorem Rich.physical {l : Level} (h : Rich l) :
    ∃ y : Values, ∀ᶠ b in 𝓝 y, ∃ I p w, data.CartesianMotion I p w ∧ (0:ℝ) ∈ I ∧
      (p 0,w 0) ∈ shell l ∧ record p 0 = b := by
  obtain ⟨y,v⟩ := h.2
  refine ⟨y,?_⟩
  filter_upwards [v] with b hb
  obtain ⟨r,k,rfl⟩ := hb
  obtain ⟨I,z,i,a,c⟩ := data.launch (x:=relative r) (r.1.admissible.mpr k.1.1)
  have eq : (data.body (z 0).1,data.body (z 0).2) = r := by
    rw [a]; exact data.restore_rel k.1
  refine ⟨I,_,_,c.lift,i,eq.symm ▸ k,?_⟩
  exact (reading_on c.lift i).trans (congrArg rows eq)

abbrev Vars (κ : Type) (n : ℕ) := κ ⊕ (Fin n × Fin 8)
abbrev Test (κ : Type) (n : ℕ) := MvPolynomial (Vars κ n) ℝ
def mark {κ : Type} {n : ℕ} (u : κ → ℝ) (x : Fin n → Values) : Vars κ n → ℝ :=
  Sum.elim u (fun i => x i.1 i.2)

/-- The clock variables and all 8n readings can now be tested on a
product of infinite sets. -/
lemma Rich.free {l : Level} (h : Rich l) {κ : Type} {n : ℕ} {P : Test κ n}
    (k : ∀ u r, FastGrid.On (shell l) r →
      MvPolynomial.eval (mark u (rows ∘ r)) P = 0) : P = 0 := by
  obtain ⟨z,o⟩ := h.2
  obtain ⟨ε,e,b⟩ := Metric.mem_nhds_iff.mp o
  let box (j : Fin 8) := Ioo (z j-ε) (z j+ε)
  apply MvPolynomial.funext_set (Sum.elim (fun _ => univ) (fun i => box i.2))
  · rintro (i|⟨i,j⟩)
    · exact infinite_univ
    · exact Ioo_infinite (show z j - ε < z j + ε by linarith)
  intro y v
  have hit (i : Fin n) : (fun j => y (.inr (i,j))) ∈ rows '' shell l := by
    apply b
    rw [Metric.mem_ball,dist_pi_lt_iff e]
    intro j
    have t : y (.inr (i,j)) ∈ box j := v (.inr (i,j)) (mem_univ _)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [t.1,t.2]
  choose r a f using hit
  have eq : mark (fun i => y (.inl i)) (rows ∘ r) = y := by
    funext i
    rcases i with i|⟨i,j⟩
    · rfl
    exact congrFun (f i) j
  rw [map_zero,← eq]
  exact k _ _ a

end
end Three.OneJet
