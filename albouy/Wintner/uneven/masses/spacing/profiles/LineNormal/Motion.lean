module

public import LineNormal.Change

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


namespace Shift
variable (S : Shift)

lemma deriv (w : Row Label ℝ) (d : HasDerivAt Q w (S.atDate t)) (r : ℝ) (i : Label) :
    HasDerivAt (fun t=>r • S.R (Q (S.atDate t) i))
      ((r*(S.c^3)⁻¹) • S.R (w i)) t := by
  have z:=(hasDerivAt_pi.mp d i).scomp t (S.dtime t)
  have y:=(S.R.hasFDerivAt.comp_hasDerivAt t z).const_smul r
  rw [map_smul,smul_smul] at y
  exact y

lemma first (d : HasDerivAt Q (V₀ (S.atDate t)) (S.atDate t)) :
    HasDerivAt (S.posAt Q) (S.velAt V₀ t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have v:=S.deriv _ d (S.c^2) i
  rw [show S.c^2*(S.c^3)⁻¹=S.c⁻¹ from by have k:=S.pos; field_simp] at v
  have j:=((hasDerivAt_id' t).smul_const S.drift).const_add S.base
  rw [one_smul] at j
  exact v.add j

lemma second (d : HasDerivAt V₀ (Four.force m (Q (S.atDate t))) (S.atDate t)) :
    HasDerivAt (S.velAt V₀) (Four.force m (S.posAt Q t)) t := by
  have k:=S.pos
  rw [posAt,S.forces _ (by positivity)]
  apply hasDerivAt_pi.mpr
  intro i
  have v:=S.deriv _ d S.c⁻¹ i
  rw [show S.c⁻¹*(S.c^3)⁻¹=((S.c^2)⁻¹)^2 by field_simp] at v
  exact v.add_const S.drift

lemma run (h : Four.Physical m I Q V₀) {b : ℝ}
    (p : ∀ t>b,S.atDate t∈I) :
    Four.Physical m (Ioi b) (S.posAt Q) (S.velAt V₀) := by
  have k:=S.pos
  exact ⟨h.mass,isOpen_Ioi,isPreconnected_Ioi,
    fun t g=>S.apart (h.apart _ (p t g)) _ (pow_pos k 2),
    fun t g=>S.first (h.first _ (p t g)),fun t g=>S.second (h.second _ (p t g))⟩

end Shift

end LineNormal
