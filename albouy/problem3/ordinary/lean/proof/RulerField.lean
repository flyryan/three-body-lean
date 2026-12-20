import RulerForce

/-! A field evaluation on the level. The two-velocity argument works with any pair of nonzero axes satisfying the linear and acceleration tests. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


structure At (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot)
    (φ : Phase →+* E) : Prop where
  level : S ⊆ m.shell h ℓ
  kernel : RingHom.ker φ=equationsOf S

namespace At
variable (w : At m h ℓ S φ)
include w

lemma valid : ∀ r∈S, m.Valid r := fun _ i => (w.level i).1
lemma vanishes (f) : φ f=0 ↔ f∈equationsOf S := by rw [←RingHom.mem_ker,w.kernel]
lemma energy : φ m.H=φ (sc h) := by
  rw [←sub_eq_zero,←map_sub,w.vanishes]
  exact (joint_le.mp (level_below w.level)).1

lemma variation (z : Law Z) (l : Fibre.Fixes φ Z) : Vertical m φ (Z ∘ φ) := by
  obtain ⟨b,a⟩ := (Fibre.fixes_iff z).mp l
  exact ⟨z.pre φ,b,a,by rw [Function.comp_apply,w.energy,b]⟩

lemma residual (a : Law D) (b : ∀ x, D (φ (sc x))=0)
    (d : ∀ i, D (φ (position i))=φ (velocity i)) :
    Vertical m φ (error m φ D) := by
  have r : Rule φ (D ∘ φ) := a.pre φ
  have s : Rule φ (φ ∘ m.derivative) := m.law.post φ
  exact ⟨r.minus s,fun x => by rw [error,b,m.dsc,map_zero,sub_zero],
    fun i => by rw [error,d,position,m.Dq,velocity,sub_self],
    by rw [error,w.energy,b,m.D_H,map_zero,sub_zero]⟩

lemma axes_exist (p : (equationsOf S).IsPrime) :
    ∃ t, ∀ j, φ ∘ Axial.axis t j position≠0 := by
  obtain ⟨r,i⟩ := has_snapshot p
  obtain ⟨t,n⟩ := selected (w.valid _ i)
  refine ⟨t,fun j q => n j ?_⟩
  rw [←read_q (w.valid _ i),←hom]
  funext k
  exact (w.vanishes _).mp (congrFun q k) _ (Set.mem_image_of_mem relative i)

end At

end
end Three.Ruler
