module

public import LineOpen.Theorem

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

open MvPolynomial

def restore (a : ℝ) (v : Fin 3→ℝ) : Vec ℝ := Fin.cons a (fun i=>v i*a)

lemma unscale {a : ℝ} (d : a≠0) (v : Fin 3→ℝ) : ratios (restore a v)=v := by
  funext i
  simp only [restore,ratios,Fin.cons_zero,Fin.cons_succ,mul_div_cancel_right₀ _ d]

lemma recover {m : Vec ℝ} (h : m 0≠0) : restore (m 0) (ratios m)=m := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp only [restore,ratios,Fin.cons_succ,div_mul_cancel₀ _ h]

theorem continuous_restore (a : ℝ) : Continuous (restore a) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_const
  · simp only [restore,Fin.cons_succ]
    fun_prop

def region (P : Equation) := {m : Vec ℝ | m 0 ≠ 0 ∧ aeval (ratios m) P ≠ 0}

theorem region_open (P : Equation) : IsOpen (region P) := by
  rw [isOpen_iff_mem_nhds]
  intro m h
  obtain ⟨h₀,h₁⟩:=h
  have c : ContinuousAt ratios m := by
    apply continuousAt_pi.mpr
    intro i
    exact (continuous_apply i.succ).continuousAt.div (continuous_apply 0).continuousAt h₀
  have r := (RealPatch.continuous_values P).continuousAt.comp c
  exact inter_mem ((continuous_apply 0).continuousAt.eventually_ne h₀) (r.eventually_ne h₁)

theorem near {P : Equation} (e : P≠0) {U : Set (Vec ℝ)} {m : Vec ℝ} (h : m 0≠0)
    (k : IsOpen U) (p : m∈U) : (U ∩ region P).Nonempty := by
  have r : ratios m ∈ restore (m 0) ⁻¹' U := by
    change restore _ _ ∈ U
    rwa [recover h]
  obtain ⟨x,g,s⟩:=(RealPatch.dense_ne_zero P e).exists_mem_open
    (k.preimage (continuous_restore (m 0))) ⟨_,r⟩
  exact ⟨restore (m 0) x,s,h,by rwa [unscale h]⟩

lemma pos_open : IsOpen {m : Vec ℝ | ∀ i, 0<m i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (continuous_apply i)

lemma rationals : DenseRange (fun m : Vec ℚ=>fun i=>(m i:ℝ)) :=
  DenseRange.piMap (f:=fun _ : Label=>fun r : ℚ=>(r:ℝ)) (fun _=>Rat.denseRange_cast)

end LineOpen
