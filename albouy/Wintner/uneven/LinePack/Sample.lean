module

public import LinePack.Boundary

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

/-- The order is the order of the limit velocities. -/
def specimen : Vec ℝ := ![195,52,21,780]

lemma specimen_pos (i : Label) : 0<specimen i := by fin_cases i <;> norm_num [specimen]

lemma specimen_separate : Function.Injective specimen := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [specimen]

lemma normalized_specimen (g : 0<G) :
    mass (fun i=>G*specimen i) = specimen := by
  funext i
  have w : specimen 0=195:=rfl
  rw [mass,LineGuard.factor,w]
  field_simp

lemma only_rate (b : Balanced specimen 3 6 l) : l=8 := by
  have t:=(b.centrality (by norm_num) (by norm_num)).row1
  norm_num [specimen] at t
  linarith

theorem diagram (g : 0<G)
    (s : Separate (fun i=>G*specimen i) I q v u)
    (r : InOrder u 3 6) (flat : ∀ᶠ t in atTop,leanOn (q t)) : Plane I q := by
  have b : Function.Injective (fun i=>G*specimen i) :=
    fun _ _ e=>specimen_separate (mul_left_cancel₀ g.ne' e)
  apply fixed_of_chart s r (by norm_num) (by norm_num) flat b
  rw [normalized_specimen g]
  intro l f
  rw [only_rate f]
  exact sample.2

theorem unequal_gaps (g : 0<G)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*(![195,52,21,780] : Vec ℝ) j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (line : ∀ i,u i-u 0=((![0,2,3,6] : Vec ℝ) i/2) • (u 1-u 0)) :
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ i j, (q t i-q t j) ⬝ᵥ n=0 :=
  diagram g ⟨Four.newton g specimen_pos op conn h dq dv,late,distinct,limit⟩ line flat

end LinePack
