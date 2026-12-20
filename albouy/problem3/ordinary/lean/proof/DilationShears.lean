import DilationTransfer

/-! Horizontal freedom gives all four infinitesimal changes of the two columns. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial
variable {a b c d : ℝ}


lemma skew_map (m : Data) (g : ℝ →+* E) (a b c d : ℝ) :
    Sphere.skew m g (g a) (g b) (g c) (g d)=g (Sphere.skew m (RingHom.id ℝ) a b c d) := by
  simp only [Sphere.skew,RingHom.id_apply,map_mul,map_sub,map_add]

lemma total (w : Ruler.At m h ℓ S φ)
    (u : ∀ W, Sphere.spin m (φ.comp sc) (φ ∘ position) W=0 →
      Moves (φ.comp sc) (φ ∘ position) W) :
    Restriction.All (positionEquations S) := by
  let g := φ.comp sc
  have p {a b c d : ℝ} (t : Sphere.skew m (RingHom.id ℝ) a b c d=0) :
      Restriction.Holds (positionEquations S) a b c d := by
    have l : Sphere.spin m g (φ ∘ position)
        (mix (φ ∘ position) (g a) (g b) (g c) (g d))=0 := by
      rw [momentum,skew_map,t,map_zero,zero_smul]
    obtain ⟨D,d,k⟩ := u _ l
    exact restriction w d k
  have x := m.h₁.ne'
  have y := m.h₂.ne'
  have z := m.h₃.ne'
  have e : α m*γ m-β m*β m≠0 := by
    rw [show α m*γ m-β m*β m=m.det by unfold α γ β Data.det;ring]
    exact m.det_pos.ne'
  apply Restriction.Holds.complete _ _ _ (inv_pos.mpr m.h₂).ne' e
  all_goals apply p
  all_goals simp only [Sphere.skew,RingHom.id_apply,α,γ]
  all_goals field_simp
  all_goals ring

end
end Three.Dilation
