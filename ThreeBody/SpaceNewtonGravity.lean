module

public import ThreeBody.SpaceNewtonPull

/-! # Error transport from three oriented pair forces -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

/-- The coordinates are indexed by the pairs 12, 23, 13 in this order. -/
def gaps (p : Triple3) := (p.2.1-p.1,p.2.2-p.2.1,p.2.2-p.1)

def Apart (p : Triple3) (d : ℝ) :=
  d ≤ ‖p.2.1-p.1‖ ∧ d ≤ ‖p.2.2-p.2.1‖ ∧ d ≤ ‖p.2.2-p.1‖

lemma Apart.ordinary (ha : Apart P d) (hd : 0 < d) : Sundman.ordinary P := by
  rw [ordinary_edges,← norm_pos_iff,← norm_pos_iff,← norm_pos_iff,norm_sub_rev P.1]
  exact ⟨hd.trans_le ha.1,hd.trans_le ha.2.1,hd.trans_le ha.2.2⟩

def pulls (p : Triple3) : Triple3 :=
  (pull (p.2.1-p.1),pull (p.2.2-p.2.1),pull (p.2.2-p.1))

def gravity (M : Masses) (p : Triple3) : Triple3 :=
  (M.G • (M.m₂ • p.1 + M.m₃ • p.2.2),
   M.G • (M.m₃ • p.2.1 - M.m₁ • p.1),
   M.G • (-(M.m₁ • p.2.2) - M.m₂ • p.2.1))

lemma gravity_sub (M : Masses) (p q : Triple3) :
    gravity M p - gravity M q = gravity M (p-q) := by
  simp only [gravity,Prod.mk_sub_mk,Prod.fst_sub,Prod.snd_sub]
  congr 1
  · module
  congr 1 <;> module

lemma split_bound (h : ‖P‖ ≤ ρ) :
    ‖P.1‖ ≤ ρ ∧ ‖P.2.1‖ ≤ ρ ∧ ‖P.2.2‖ ≤ ρ := by
  rwa [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at h

lemma join_bound (ha : ‖P.1‖ ≤ ρ) (hb : ‖P.2.1‖ ≤ ρ) (hc : ‖P.2.2‖ ≤ ρ) :
    ‖P‖ ≤ ρ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ha (max_le hb hc)

lemma gravity_norm (M : Masses) (hp : ‖P‖ ≤ ρ) :
    ‖gravity M P‖ ≤ M.G * M.total * ρ := by
  have h (a b : ℝ) (w : E) (_ha : 0 < a) (_hb : 0 < b) (hs : a+b ≤ M.total)
      (hw : ‖w‖ ≤ a*ρ+b*ρ) : ‖M.G • w‖ ≤ M.G * M.total * ρ := by
    rw [norm_smul,Real.norm_of_nonneg M.grav.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ M.grav.le
    rw [←add_mul] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right hs ((norm_nonneg _).trans hp))
  obtain ⟨h₁,h₂,h₃⟩ := split_bound hp
  have z (a : ℝ) (ha : 0 < a) (b : E) (hb : ‖b‖ ≤ ρ) : ‖a • b‖ ≤ a * ρ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left hb ha.le
  apply join_bound
  · exact h _ _ _ M.h₂ M.h₃ (by unfold Masses.total; linarith [M.h₁])
      ((norm_add_le _ _).trans (add_le_add (z _ M.h₂ _ h₁) (z _ M.h₃ _ h₃)))
  · exact h _ _ _ M.h₃ M.h₁ (by unfold Masses.total; linarith [M.h₂])
      ((norm_sub_le _ _).trans (add_le_add (z _ M.h₃ _ h₂) (z _ M.h₁ _ h₁)))
  · apply h _ _ _ M.h₁ M.h₂ (by unfold Masses.total; linarith [M.h₃])
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    exact add_le_add (z _ M.h₁ _ h₃) (z _ M.h₂ _ h₂)

theorem gravity_lip (M : Masses) (h : ‖A-B‖ ≤ ρ) :
    ‖gravity M A - gravity M B‖ ≤ M.G * M.total * ρ := by
  rw [gravity_sub]
  exact gravity_norm M h

end Newton

end ThreeBody.Space
