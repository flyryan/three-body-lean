import PatchLevel

/-! Every continuous linear readout in Cartesian coordinates is polynomial. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

abbrev W := (Idx ⊕ Idx) → ℝ
abbrev U := Fin 8 → ℝ

lemma expand {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ j, w j • (Pi.single j 1 : ι → ℝ) = w := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

def linear (T : W →L[ℝ] U) : Fin 8 → CartesianRing :=
  fun i => ∑ j, C (T (Pi.single j 1) i) * X j

lemma formula (T : W →L[ℝ] U) (r : Snapshot) :
    observeAt (linear T) r = T (cartVars r) := by
  funext i
  have h := congrFun (congrArg T (expand (cartVars r))) i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [observeAt, linear, map_sum, map_mul, eval_C, eval_X, mul_comm]

lemma left (L : U →L[ℝ] W) (e : Function.Injective L) :
    ∃ T : W →L[ℝ] U, T.comp L = (ContinuousLinearEquiv.refl ℝ U).toContinuousLinearMap := by
  obtain ⟨g,z⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr e)
  refine ⟨g.toContinuousLinearMap,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun z x

end
end Three.Patch
