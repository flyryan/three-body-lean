import AxialTangent

/-! Compare an extension of instantaneous tangency with the actual Newton
derivation. The difference fixes positions and energy and preserves
the two axis equations at the generic point. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {A Z : E → E}

def error (m : Data) (φ : Phase →+* E) (A : E → E) (f : Phase) :=
  A (φ f)-φ (m.derivative f)

structure Sample (m : Data) (h : ℝ) (t : Edge) (S : Set Snapshot)
    (φ : Phase →+* E) : Prop where
  level : S ⊆ m.shell h 0
  matchAt : Match m t S
  kernel : RingHom.ker φ=equationsOf S
  tri : ∃ r∈S, area r≠0

namespace Sample
variable (w : Sample m h t S φ)
include w

lemma known : φ m.H=φ (sc h) := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,w.kernel]
  exact (joint_le.mp (level_below w.level)).1

lemma residual (a : Law A) (b : ∀ x, A (φ (sc x))=0)
    (d : ∀ i, A (φ (position i))=φ (velocity i)) :
    Vertical m φ (error m φ A) := by
  have r : Rule φ (A ∘ φ) := a.pre φ
  have s : Rule φ (φ ∘ m.derivative) := m.law.post φ
  exact ⟨r.minus s,fun x => by rw [error,b,m.dsc,map_zero,sub_zero],
    fun i => by rw [error,d,position,m.Dq,velocity,sub_self],
    by rw [error,w.known,b,m.D_H,map_zero,sub_zero]⟩

lemma variation (z : Law Z) (l : Fibre.Fixes φ Z) : Vertical m φ (Z ∘ φ) := by
  obtain ⟨b,a⟩ := (Fibre.fixes_iff z).mp l
  exact ⟨z.pre φ,b,a,by rw [Function.comp_apply,w.known,b]⟩

lemma held (j) : φ ∘ line t j=0 ∧ ∀ i, φ (m.derivative (line t j i))=0 := by
  have f (i) := w.matchAt.line_eq w.level j i
  rw [←w.kernel] at f
  exact ⟨funext fun i => RingHom.mem_ker.mp (f i).1,fun i => RingHom.mem_ker.mp (f i).2⟩

lemma held_error (a : Law A) (j) : error m φ A ∘ line t j=0 := by
  funext i
  change A (φ (line t j i))-φ (m.derivative (line t j i))=0
  rw [show φ (line t j i)=0 from congrFun (w.held j).1 i,(w.held j).2,a.zero,sub_zero]

lemma held_change (z : Law Z) (j) : (Z ∘ φ) ∘ line t j=0 := by
  rw [Function.comp_assoc,(w.held j).1,dif_zero z]

end Sample

end
end Three.Axial
