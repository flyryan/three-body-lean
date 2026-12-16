module

public import ThreeBody.SpatialCongruenceDots
public import ThreeBody.SpatialCongruenceBoost

/-! # A complete test for equivalence under changes of frame -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


/-- One orthogonal map and two common shifts, for positions and velocities. -/
def Equivalent (P V Q W : Triple3) :=
  ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W

lemma a_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    a (shiftBy x (send R.toLinearIsometry P)) = R (a P) := by
  simp [a,shiftBy,diag,send]

lemma b_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    b (shiftBy x (send R.toLinearIsometry P)) = R (b P) := by
  simp [b,shiftBy,diag,send]

lemma c_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    c (shiftBy x (send R.toLinearIsometry P)) = R (c P) := by
  simp [c,shiftBy,diag,send]

lemma translated (R : E ≃ₗᵢ[ℝ] E) (P Q : Triple3)
    (hu : R (a P) = a Q) (hv : R (b P) = b Q) :
    ∃ x, shiftBy x (send R.toLinearIsometry P) = Q := by
  let x := Q.1 - R P.1
  refine ⟨x,?_⟩
  let S := shiftBy x (send R.toLinearIsometry P)
  have ha : S.1 = Q.1 := by simp [S,x,shiftBy,diag,send]
  have hb : S.2.1 = Q.2.1 := by
    have e := (a_shift R P x).trans hu
    change S.2.1 - S.1 = Q.2.1 - Q.1 at e
    rw [ha] at e
    simpa using e
  have hc : S.2.2 = Q.2.2 := by
    have e := (b_shift R P x).trans hv
    change S.2.2 - S.2.1 = Q.2.2 - Q.2.1 at e
    rw [hb] at e
    simpa using e
  exact Prod.ext ha (Prod.ext hb hc)

theorem criterion : Equivalent P V Q W ↔ rows P V = rows Q W ∧ skew P V = skew Q W := by
  constructor
  · rintro ⟨R,x,y,rfl,rfl⟩
    simp only [rows,data,skew,a_shift,b_shift,c_shift,LinearIsometryEquiv.inner_map_map]
    trivial
  rintro ⟨h,hd⟩
  obtain ⟨R,hr⟩ := alignment _ _ (gram h hd)
  obtain ⟨x,hx⟩ := translated R P Q (hr 0) (hr 1)
  obtain ⟨y,hy⟩ := translated R V W (hr 2) (hr 3)
  exact ⟨R,x,y,hx,hy⟩

end ThreeBody.Space.Congruence
