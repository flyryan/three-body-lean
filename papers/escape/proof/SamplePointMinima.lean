import SamplePointBound

/-! Global minimizers exist on the common sublevel box. Their equation error tends to zero. -/
namespace Three.SamplePoint
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable {φ : R →+* ℝ} {f : MvPolynomial ι R} {d : ℕ} {u : ι → ℝ}

lemma minimize (hd : 0<d) (e : eval₂Hom φ u f = 0) {L : ℝ} (hL : 0 ≤ L) :
    ∃ x ∈ cube u d, ∀ y, cost φ f d L x ≤ cost φ f d L y := by
  have b : u ∈ cube u d := inside hd hL e le_rfl
  have k : IsCompact (cube u d) := isCompact_Icc
  obtain ⟨x,h,j⟩ := k.exists_isMinOn ⟨u,b⟩ (smooth_cost φ f d L).continuousOn
  refine ⟨x,h,fun y => ?_⟩
  rcases le_total (cost φ f d L y) (cost φ f d L u) with r|r
  · exact j (inside hd hL e r)
  exact (j b).trans r

lemma exact_limit (hd : 0<d) (e : eval₂Hom φ u f = 0)
    {x : ℕ → ι → ℝ} {a : ι → ℝ} {L : ℕ → ℝ}
    (h : ∀ i, cost φ f d (L i) (x i) ≤ cost φ f d (L i) u)
    (hl : Tendsto L atTop atTop) (hx : Tendsto x atTop (𝓝 a)) :
    eval₂Hom φ a f = 0 := by
  have g := ((polynomial φ f).continuousAt.tendsto.comp hx).pow 2
  have n : 0 < (↑(2*d) : ℝ) := by positivity
  have v := (tendsto_const_nhds (x:=weight d u / (↑(2*d):ℝ))).div_atTop hl
  have w : Tendsto (fun i => (eval₂Hom φ (x i) f)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    · exact Eventually.of_forall fun i => sq_nonneg _
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi,le_div_iff₀ n]
    have r := h i
    simp only [cost,e,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at r
    rw [mul_comm _ (↑(2*d):ℝ),←mul_assoc,mul_right_comm] 
    exact (le_add_of_nonneg_right (nonneg (x i) d)).trans r
  exact sq_eq_zero_iff.mp (tendsto_nhds_unique g w)

end
end Three.SamplePoint
