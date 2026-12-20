import SpinAxisTransfer

/-! Locate the two axes with respect to angular momentum at every state. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


def Aligned (t : Edge) (i : Bool) (ℓ : V ℝ) (q : Point) :=
  axis t i q ×₃ ℓ=0 ∧ ℓ ⋆₃ axis t (!i) q=0

def Sector (t : Edge) (i : Bool) (ℓ : V ℝ) (r : Snapshot) :=
  Aligned t i ℓ r.1.pair ∧ Aligned t i ℓ r.2.pair

lemma angular (s : r∈m.shell h ℓ) (p : twin m t=Jacobi.opposite m (Axial.right t)) :
    (2*m.mass) • ℓ=
      Axial.a m t • (Axial.B t r.1.pair ×₃ Axial.B t r.2.pair)+
      Axial.b m t • (Axial.H t r.1.pair ×₃ Axial.H t r.2.pair) := by
  have j := s.1.2.1
  unfold Centered at j
  rw [←Axial.diagonal p,Axial.absolute,j,zero_cross,sub_zero,s.2.2,mul_smul]

lemma alignment {x u y v : V ℝ} {c d : ℝ}
    (j : Orth x u y v) (n : c≠0) (z : c • ℓ=d • (y ×₃ v)) :
    (x ×₃ ℓ=0 ∧ ℓ ⋆₃ y=0) ∧ (u ×₃ ℓ=0 ∧ ℓ ⋆₃ v=0) := by
  have l : ℓ=(c⁻¹*d) • (y ×₃ v) := by
    rw [mul_smul,←z,inv_smul_smul₀ n]
  rw [l,cross_scaled,cross_scaled,j.parallel.1,j.parallel.2,mul_dot,mul_dot,
    cross_dot_l,cross_dot_r,smul_zero,mul_zero]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

lemma sector (s : r∈m.shell h ℓ) (p : twin m t=Jacobi.opposite m (Axial.right t))
    (e : Pair t r) (z : Fixed t i r) : Sector t i ℓ r := by
  have j := angular s p
  have n := mul_ne_zero (two_ne_zero (α:=ℝ)) m.mass_pos.ne'
  unfold Pair at e
  cases i
  · change Axial.B t r.1.pair ×₃ Axial.B t r.2.pair=0 at z
    rw [z,smul_zero,zero_add] at j
    exact alignment e n j
  change Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0 at z
  rw [z,smul_zero,add_zero] at j
  exact alignment e.swap n j

end
end Three.SpinAxis
