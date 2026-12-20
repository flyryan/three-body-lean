import LineKeplerConstants

/-! The generic point carries exactly the three constants at any selected Euler state. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


lemma scalar_at (w : Ruler.At m h ℓ S φ) (z : Phase) (c : ℝ)
    (f : ∀ r∈S, observe (relative r) z=c) : φ z=scalar φ c := by
  change φ z=φ (sc c)
  rw [←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,j,rfl⟩
  rw [map_sub,read_scalar (w.valid r j),f _ j,sub_self]

lemma vector_at (w : Ruler.At m h ℓ S φ) (z : V Phase) (c : V ℝ)
    (f : ∀ r∈S, observe (relative r) ∘ z=c) : φ ∘ z=scalar φ ∘ c :=
  funext fun i => scalar_at w (z i) (c i) (fun r h => congrFun (f r h) i)

structure Images (φ : Phase →+* E) (k : ℝ) (b : Snapshot) : Prop where
  H_at : φ ∘ H=scalar φ ∘ moment b
  A_at : φ ∘ A k=scalar φ ∘ eccentric k b
  E_at : φ (E₂ k)=scalar φ (energy k b)

theorem images (w : Ruler.At m h ℓ S φ)
    (u : ∀ z∈S, Same m t r z) (j : Same m t r b) :
    Images φ (μ m t) b := by
  constructor
  · exact vector_at w _ _ fun z i => (read_H (u z i).valid).trans
      ((u z i).spin.trans j.spin.symm)
  · exact vector_at w _ _ fun z i => (read_A (u z i).valid _).trans
      ((u z i).lenz.trans j.lenz.symm)
  exact scalar_at w _ _ fun z i => (read_E (u z i).valid _).trans
    ((u z i).speed.trans j.speed.symm)

end
end Three.LineKepler
