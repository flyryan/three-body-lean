import RigidityMatrix

/-! When the acceleration plane stays invariant, the same affine law governs all three inverse cubes. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma scalar_pull (m : Data) (g : ℝ →+* E) (a : E) (Q : Idx → E) :
    pull m g (fun _ => a/(-(g m.mass))) Q=a • Q := by
  rw [common,mul_div_cancel₀ _ (neg_ne_zero.mpr ((map_ne_zero_iff g g.injective).mpr
    m.mass_pos.ne'))]

lemma scalar_force (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (e : pull m g f Q=a • Q) : ∀ i j, f i=f j := by
  have k := recover n (e.trans (scalar_pull m g a Q).symm)
  intro i j
  rw [k]

lemma affine (h : Delta g D) (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (e : D ∘ Q=pull m g f Q) (z : D ∘ pull m g f Q=a • Q+b • pull m g f Q) :
    ∃ p s : E, ∀ i, D (f i)=p+s*f i := by
  obtain ⟨u,v,k⟩ := repeated m g f Q
  rw [change_pull m h,e,k] at z
  let j := fun _ : Edge => (a+v)/(-(g m.mass))
  have c : pull m g (D ∘ f) Q=pull m g ((1:E) • j+(b-u) • f) Q := by
    rw [pull_pair,one_smul,show pull m g j Q=(a+v) • Q from scalar_pull m g _ Q]
    funext i
    have y := congrFun z i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at y ⊢
    linear_combination y
  exact ⟨_,b-u,fun i => by
    have l := congrFun (recover n c) i
    rw [one_smul] at l
    exact l⟩

end
end Three.Rigidity
