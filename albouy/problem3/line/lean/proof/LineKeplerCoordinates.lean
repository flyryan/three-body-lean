import LineKeplerRead

/-! Algebraic expressions for all three Kepler readings at the real and generic points. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


lemma mass_eval (φ : Phase →+* E) (k : ℝ) :
    φ (E₂ k)=Hodograph.energy (φ (sc k)) (φ R) (φ ∘ U) := by
  rw [E₂,map_sub,map_dot,map_mul,map_mul,map_ofNat,Fibre.inverse,
    Hodograph.energy,div_eq_mul_inv,R]

lemma eccentric_eval (φ : Phase →+* E) (k : ℝ) :
    φ ∘ A k=Hodograph.eccentric (φ (sc k)) (φ ∘ N) (φ ∘ U) (φ ∘ H) := by
  have z (x y : V Phase) : φ ∘ (x-y)=φ ∘ x-φ ∘ y := funext fun _ => map_sub _ _ _
  rw [A,z,map_cross,smap,Hodograph.eccentric]

lemma read_E (a : m.Valid r) (k : ℝ) : observe (relative r) (E₂ k)=energy k r := by
  rw [mass_eval,read_scalar a,read_R a,read_U a,energy]

lemma read_A (a : m.Valid r) (k : ℝ) :
    observe (relative r) ∘ A k=eccentric k r := by
  rw [eccentric_eval,read_scalar a,read_N a,read_U a,read_H a,eccentric]

lemma original (φ : Phase →+* E) : φ R • (φ ∘ N)=φ ∘ X := by
  rw [N,smap,Fibre.inverse,←show R=rootVar .x from rfl,smul_inv_smul₀ (size_ne φ)]

lemma normalized (φ : Phase →+* E) : (φ ∘ N) ⋆₃ (φ ∘ N)=1 := by
  rw [N,smap,Fibre.inverse]
  exact Collinear.normalized φ .x

lemma norm (a : m.Valid r) : bearing r ⋆₃ bearing r=1 := by rw [←read_N a];exact normalized _

lemma expand (a : m.Valid r) : radius r • bearing r=x r.1.pair := by
  rw [←read_R a,←read_N a,original,read_X a]

end
end Three.LineKepler
