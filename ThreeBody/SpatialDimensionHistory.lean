module

public import ThreeBody.SpatialDimensionSlice

/-! # Adaptive scalar measurements and agreement on an injective curve -/
@[expose] public section
noncomputable section
open Set Filter Metric Module
open scoped Topology
namespace ThreeBody.MeasurementDimension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x : E} {f : E → ℝ} {L : E →L[ℝ] ℝ}

/-- The rule for the next real observation is allowed to depend on every
previous number. The most recent answer is at the head of the list. -/
def answers {α : Type} (F : List ℝ → α → ℝ) (x : α) : List ℝ → ℕ → List ℝ
  | past,0 => past
  | past,n+1 => answers F x (F past x :: past) n

lemma pullback {D E : Type} (F : List ℝ → E → ℝ) (j : D → E) (z : D)
    (past : List ℝ) (m : ℕ) :
    answers (fun p u => F p (j u)) z past m=answers F (j z) past m := by
  induction m generalizing past with
  | zero => rfl
  | succ m ih => exact ih _

/-- Smoothness is required as a function of the unknown only, with the
previous answers held fixed. There is no continuity assumption on the policy. -/
def Smooth (F : List ℝ → E → ℝ) (U : Set E) : Prop :=
  ∀ p, ∀ x∈U, ContDiffAt ℝ 1 (F p) x

def Shared (F : List ℝ → E → ℝ) (U : Set E) (past : List ℝ) (m : ℕ) : Prop :=
  ∃ (a b : ℝ) (g : ℝ → E) (out : List ℝ), a<b ∧ MapsTo g (Ioo a b) U ∧
    InjOn g (Ioo a b) ∧ ContinuousOn g (Ioo a b) ∧
    ∀ r∈Ioo a b, answers F (g r) past m=out

variable {F : List ℝ → E → ℝ} {past : List ℝ} {m : ℕ}

lemma start (ho : IsOpen U) (hu : U.Nonempty) (hd : 0<finrank ℝ E) :
    Shared F U past 0 := by
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp hd
  obtain ⟨x,hx⟩ := hu
  let g : ℝ → E := fun t => x+t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have h : g ⁻¹' U ∈ 𝓝 (0:ℝ) :=
    hg.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [g] using hx))
  obtain ⟨a,b,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  refine ⟨a,b,g,past,hr.1.trans hr.2,fun _ h₁ => hsub h₁,?_,
    hg.continuousOn,fun _ _ => rfl⟩
  exact fun _ _ _ _ he => smul_left_injective ℝ hv (add_left_cancel he)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma extend {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {V : Set D}
    {j : D → E} (hm : MapsTo j V U) (hj : InjOn j V) (hc : ContinuousOn j V)
    {a : ℝ} (he : ∀ z∈V, F past (j z)=a)
    (h : Shared (fun p u => F p (j u)) V (a::past) m) : Shared F U past (m+1) := by
  obtain ⟨b,c,g,out,hu,hs,hi,hg,hh⟩ := h
  refine ⟨b,c,j ∘ g,out,hu,hm.comp hs,hj.comp hi hs,hc.comp hg hs,?_⟩
  intro r hr
  rw [answers,Function.comp_apply,he _ (hs hr),←pullback]
  exact hh r hr

end ThreeBody.MeasurementDimension
