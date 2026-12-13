module

public import ThreeBody.EscapeSaturation

/-! # Dimension of all projected orbits from a lower-dimensional slice -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open MeasureTheory
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
variable {F : E → E} {O : Set E} {Z : A → E}
variable (hO : IsOpen O) (hs : ∀ x ∈ O, ContDiffAt ℝ 1 F x)
variable (hz : Differentiable ℝ Z) (proj : E →L[ℝ] B)
include hO hs hz

theorem reached_dim :
    dimH (reached F O Z proj) ≤ ↑(Module.finrank ℝ A + 1) := by
  let g : A × ℝ → E × ℝ := fun p => (Z p.1,p.2)
  have hg : Differentiable ℝ g :=
    (hz.comp differentiable_fst).prodMk differentiable_snd
  have hsub : reached F O Z proj ⊆ proj '' ends F O (range g) := by
    rintro _ ⟨a,T,z,hT,hz₀,hz',rfl⟩
    exact ⟨z T,⟨T,z,hT,⟨(a,T),by simp [g,hz₀]⟩,hz',rfl⟩,rfl⟩
  have hdim := hg.dimH_range_le
  rw [Module.finrank_prod,Module.finrank_self] at hdim
  exact (dimH_mono hsub).trans ((proj.lipschitzWith.dimH_image_le _).trans
    ((ends_dim hO hs _).trans hdim))

theorem bad_dim : dimH (bad F O Z proj) ≤ ↑(Module.finrank ℝ A + 1) := by
  have hn : ∀ x ∈ O, ContDiffAt ℝ 1 (-F) x := fun x hx => (hs x hx).neg
  rw [bad,dimH_union]
  exact max_le (reached_dim hO hs hz proj) (reached_dim hO hn hz proj)

theorem avoid (hd : Module.finrank ℝ A + 1 < Module.finrank ℝ B) :
    Dense (bad F O Z proj)ᶜ :=
  dense_compl_of_dimH_lt_finrank ((bad_dim hO hs hz proj).trans_lt (Nat.cast_lt.mpr hd))

end ThreeBody.Release.Escape
