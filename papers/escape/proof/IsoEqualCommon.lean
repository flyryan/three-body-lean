import IsoEqualData

/-! All three acceleration factors coincide whenever the three inverse radii do. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


def omega (m : Data) : Phase := -sc m.G*(sc m.m₁+sc m.m₂+sc m.m₃)*invVar .x^3

theorem along (m : Data) (w : Same φ invVar) (t : Edge) :
    φ ∘ B t (m.derivative ∘ velocity) = φ (omega m) • (φ ∘ B t position) := by
  rw [IsoJets.base m (w (Axial.left t) (Axial.right t))]
  have eq : φ (baseForce m t)=φ (omega m) := by
    rw [baseForce,map_mul,map_add,map_mul,map_pow,map_mul,map_pow,w t .x,w (Axial.left t) .x]
    cases t <;>
      simp only [omega,IsoJets.first,IsoJets.second,twin,apex,Axial.left,Axial.right,Jacobi.opposite,
        reduceCtorEq,↓reduceIte,map_mul,map_add,map_pow] <;> ring
  rw [eq]

theorem inverse (v : m.Valid r) (l : Same (evaluate m r n) length) : Same (evaluate m r n) invVar := by
  intro i j
  have h : evaluate m r n (rootVar i)=evaluate m r n (rootVar j) := by
    apply square_eq
    · rw [map_add,Jacobi.root_value v,Jacobi.root_value v]
      exact (add_pos (Place.positive v _) (Place.positive v _)).ne'
    rw [←square,←square]
    exact l i j
  apply ((root_unit i).map (evaluate m r n)).mul_left_cancel
  rw [←map_mul,inverses,h,←map_mul,inverses]

end
end Three.IsoEqual
