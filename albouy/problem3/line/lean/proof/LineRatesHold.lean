import LineRatesAlgebraic

/-! Convert between a scalar variation and a spatial variation -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


variable [LinearOrder E] (d : Frame m h φ F g f σ) (z : Law Z)
    (k : ∀ a, F a = 0 → Z a = 0)
include d z k

lemma Frame.vector_fixed (x : E) (b : Z x = 0) : Z ∘ (x • n φ) = 0 := by
  have a : Z ∘ n φ = 0 := funext fun i => k _ (congrFun d.fixed i)
  rw [dif_smul z,b,a,smul_zero,zero_smul,zero_add]

lemma Frame.pin (i : Z (left g φ) = 0) (j : Z (right g φ) = 0) :
    Fibre.Fixes φ Z := by
  have c (r : ℝ) := k _ (d.source.real r)
  have a : Z ∘ X g φ = 0 := by rw [d.pos_vectors.1,d.vector_fixed z k _ i]
  have b : Z ∘ Y g φ = 0 := by rw [d.pos_vectors.2,d.vector_fixed z k _ j]
  have e := (d.source.constant c).differentiate z (Fibre.first φ) (Fibre.second φ)
  rw [X,e.1] at a
  rw [Y,e.2] at b
  exact (fixes_pair z).mpr ⟨c,g.vanish.mp ⟨a,b⟩⟩

lemma Frame.velocity (b : ∀ i, Z (φ (velocity i)) = 0) :
    Z (speed g φ) = 0 ∧ Z (rate g φ) = 0 := by
  have a : Z ∘ n φ = 0 := funext fun i => k _ (congrFun d.fixed i)
  have c (r : ℝ) := k _ (d.source.real r)
  have e := (d.source.constant c).differentiate z (speed₁ φ) (speed₂ φ)
  obtain ⟨i,j⟩ := velocity_pair.mp b
  rw [i,j] at e
  have p := (g.vanish (x:=0) (y:=0)).mpr ⟨rfl,rfl⟩
  simp only [speed,rate,dif_dot z,a,Jacobi.U,Jacobi.W,e.1,e.2,p.1,p.2,zero_dot,dot_zero,zero_add,and_self]

end
end Three.LineAxis
