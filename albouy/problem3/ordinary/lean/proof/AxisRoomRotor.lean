import SpinAxisFinal

/-! All of the angular momentum comes from a single rotating vector. -/
namespace Three.AxisRoom
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


def rotor (m : Data) (t : Edge) (i : Bool) (ℓ : V ℝ) :=
  ((2*m.mass)/(if i then Axial.a m t else Axial.b m t)) • ℓ

lemma rotor_ne (m : Data) (t : Edge) (i : Bool) (k : ℓ≠0) : rotor m t i ℓ≠0 :=
  smul_ne_zero (div_ne_zero (mul_ne_zero (two_ne_zero (α:=ℝ)) m.mass_pos.ne')
    (by cases i; exact (Axial.bpos _ _).ne'; exact (Axial.apos _ _).ne')) k

lemma ratio {p q : ℝ} {v : V ℝ} (n : q≠0) (e : p • ℓ=q • v) :
    v=(p/q) • ℓ := by
  rw [div_eq_inv_mul,mul_smul,e,inv_smul_smul₀ n]

lemma rotation (s : r∈m.shell h ℓ) (p : twin m t=Jacobi.opposite m (Axial.right t))
    (z : Fixed t i r) :
    axis t (!i) r.1.pair ×₃ axis t (!i) r.2.pair=rotor m t i ℓ := by
  have j := angular s p
  cases i
  · change Axial.B t r.1.pair ×₃ Axial.B t r.2.pair=0 at z
    rw [z,smul_zero,zero_add] at j
    exact ratio (Axial.bpos _ _).ne' j
  change Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0 at z
  rw [z,smul_zero,add_zero] at j
  exact ratio (Axial.apos _ _).ne' j

lemma axis_rates (s : r∈m.shell h ℓ) (p : twin m t=Jacobi.opposite m (Axial.right t))
    (z : Fixed t i r) (j : Bool) :
    axis t j r.1.pair ×₃ axis t j r.2.pair=(if j=i then 0 else rotor m t i ℓ) := by
  by_cases k : j=i
  · rw [ite_eq_left k,k];exact z
  rw [ite_eq_right k,show j=(!i) by cases j <;> cases i <;> trivial]
  exact rotation s p z

end
end Three.AxisRoom
