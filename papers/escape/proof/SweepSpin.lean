import SweepHeight

/-! Rotations about any axis, including the prescribed angular
momentum vector itself. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry

structure Spin (m : Data) (ω : V ℝ) (D : Phase → Phase) : Prop where
  change : m.Change D
  const : ∀ r, D (sc r)=0
  energy : D m.H=0
  angle : D ∘ m.L=(sc ∘ ω) ×₃ m.L
  turns : ∀ x∈Data.columns, D ∘ x=(sc ∘ ω) ×₃ x

theorem spin (m : Data) (ω : V ℝ) : ∃ D, m.Spin ω D := by
  obtain ⟨D,k⟩ := Transformation.exists_action (m.pure (s:=0) (t:=0) (by norm_num)) ω
  refine ⟨D,k.change,fun r => (k.action.real r).trans (map_zero _),?_,?_,?_⟩
  · rw [k.H];simp
  · simpa only [Moves,turn,zero_add,map_zero,zero_smul] using k.L
  intro x t
  simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at t
  rcases t with rfl|rfl|rfl|rfl
  · simpa only [Moves,turn,map_zero,zero_smul,zero_add] using k.action.moves_q .x
  · simpa only [Moves,turn,map_zero,zero_smul,zero_add] using k.action.moves_q .y
  · simpa only [Moves,turn,map_zero,zero_smul,zero_add] using k.action.moves_v .x
  · simpa only [Moves,turn,map_zero,zero_smul,zero_add] using k.action.moves_v .y

lemma by_columns {E : Type} [CommRing E] {φ : Phase →+* E} {Z : Phase → E}
    (d : Rule φ Z) (b : ∀ a, Z (sc a)=0) (x : ∀ p∈columns, Z ∘ p=0) :
    ∀ f, Z f=0 := by
  apply determined d b
  · rintro (i|i)
    · exact congrFun (x (edgeP .x) (by simp [columns])) i
    · exact congrFun (x (edgeP .y) (by simp [columns])) i
  · rintro (i|i)
    · exact congrFun (x (edgeV .x) (by simp [columns])) i
    · exact congrFun (x (edgeV .y) (by simp [columns])) i

namespace Spin
variable {m : Data} {ω ℓ : V ℝ} {D : Phase → Phase} {P : Ideal Phase}
  {h : ℝ} {x y : V Phase} (a : m.Spin ω D)
include a

lemma level (e : ω ×₃ ℓ=0) (w : m.joint h ℓ≤P) :
    m.joint h ℓ≤core a.change.law P := by
  obtain ⟨k,l⟩ := joint_le.mp w
  apply joint_le.mpr
  refine ⟨core_fixed _ (by rw [a.change.law.sub,a.energy,a.const,sub_zero]) k,?_⟩
  have t : D ∘ m.errL ℓ=(sc ∘ ω) ×₃ m.errL ℓ := by
    rw [errL,dif_sub a.change.law,a.angle,cross_diff,←map_cross,e,
      show sc ∘ (0:V ℝ)=0 from funext fun _ => map_zero _,
      show D ∘ (sc ∘ ℓ)=0 from funext fun _ => a.const _]
  intro i n
  change D^[n] (m.errL ℓ i)∈P
  induction n generalizing i with
  | zero => exact l i
  | succ n r =>
    have mul (b : ℝ) (j) : D^[n] (sc b*m.errL ℓ j)=sc b*D^[n] (m.errL ℓ j) := by
      clear r
      induction n with
      | zero => rfl
      | succ n k =>
        rw [Function.iterate_succ_apply',k,prodD a.change.law,a.const,zero_mul,zero_add,
          Function.iterate_succ_apply']
    have sub (p q) : D^[n] (p-q)=D^[n] p-D^[n] q := by
      clear mul r
      induction n with
      | zero => rfl
      | succ n k => rw [Function.iterate_succ_apply',k,a.change.law.sub,
          Function.iterate_succ_apply',Function.iterate_succ_apply']
    have b (j k) : D^[n] (sc (ω j)*m.errL ℓ k-sc (ω k)*m.errL ℓ j)∈P := by
      rw [sub,mul,mul]
      exact P.sub_mem (P.mul_mem_left _ (r _)) (P.mul_mem_left _ (r _))
    rw [Function.iterate_succ_apply,show D (m.errL ℓ i)=_ from congrFun t i]
    fin_cases i
    · exact b 1 2
    · exact b 2 0
    · exact b 0 1

lemma dot (s : x∈columns) (t : y∈columns) : D (x ⋆₃ y)=0 := by
  rw [dif_dot a.change.law,a.turns _ s,a.turns _ t]
  simp [cross,dot3];ring

lemma axis (s : x∈columns) : D ((sc ∘ ω) ⋆₃ x)=0 := by
  rw [dif_dot a.change.law,a.turns _ s,
    show D ∘ (sc ∘ ω)=0 from funext fun _ => a.const _,zero_dot,zero_add,dot_cycle,
    cross_self,zero_dot]

lemma volume (s : x∈columns) (t : y∈columns) :
    D (((sc ∘ ω) ×₃ x) ⋆₃ y)=0 := by
  have u : Moves D 0 (sc ∘ ω) (sc ∘ ω) := by
    rw [Moves,turn,cross_self,zero_smul,zero_add]
    exact funext fun _ => a.const _
  have v : Moves D 0 (sc ∘ ω) x := by rw [Moves,turn,zero_smul,zero_add,a.turns _ s]
  have b : Moves D 0 (sc ∘ ω) y := by rw [Moves,turn,zero_smul,zero_add,a.turns _ t]
  simpa using (u.wedge a.change.law v).dot a.change.law b

end Spin
end
end Three.RealPhase.Data
