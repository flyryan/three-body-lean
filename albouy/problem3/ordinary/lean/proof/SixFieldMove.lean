import WindowFinal

/-! Freeze the Newtonian data and all coordinate variables, varying only the real coefficients. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


def base (m : Data) (h : ℝ) (ℓ : V ℝ) := Subring.closure
  ({m.G,m.m₁,m.m₂,m.m₃,h} ∪ Set.range ℓ)

def frozen (m : Data) (h : ℝ) (ℓ : V ℝ) (δ : ℝ → ℝ) :=
  ∀ x∈base m h ℓ, δ x=0

lemma lift (d : Law δ) (k : frozen m h ℓ δ) :
    ∃ D, m.Transformation δ 0 0 0 0 D := by
  have g : m.Parameters δ 0 0 0 := by
    refine ⟨d,?_,?_,?_,?_⟩ <;>
      simp only [Rate,mul_zero,add_zero,sub_zero,zero_mul] <;>
      exact k _ (Subring.subset_closure (Or.inl (by simp)))
  exact Transformation.exists_action g 0

variable (a : m.Transformation δ 0 0 0 0 D)
include a

lemma position_fixed (i : Idx) : D (position i)=0 := by
  have b : sc ∘ (0:V ℝ)=0 := funext fun _ => map_zero sc
  have c (e) (j) : D (edgeP e j)=0 := by
    have g := a.action.moves_q e
    rw [Moves,turn,map_zero,b,zero_smul,zero_cross,zero_add] at g
    exact congrFun g j
  cases i with
  | inl j => exact c .x j
  | inr j => exact c .y j

lemma level (k : frozen m h ℓ δ) (v : m.joint h ℓ≤P) :
    m.joint h ℓ≤core a.law P := by
  obtain ⟨r,u⟩ := joint_le.mp v
  apply joint_le.mpr
  constructor
  · apply core_fixed a.law _ r
    have e := k h (Subring.subset_closure (Or.inl (by simp)))
    rw [a.law.sub,a.action.real,e,map_zero,a.H,mul_zero,add_zero,map_zero,zero_mul,sub_zero]
  intro i
  apply core_fixed a.law _ (u i)
  have e := k (ℓ i) (Subring.subset_closure (Or.inr (Set.mem_range_self i)))
  have b : sc ∘ (0:V ℝ)=0 := funext fun _ => map_zero sc
  have t := a.L
  rw [Moves,turn,add_zero,add_zero,map_zero,b,zero_smul,zero_cross,zero_add] at t
  rw [a.law.sub,a.action.real,e,map_zero,sub_zero]
  exact congrFun t i

end
end Three.SixField
