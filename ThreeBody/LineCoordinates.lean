module

public import ThreeBody.BrakeMap
public import Mathlib.Analysis.Complex.Basic

/-! # Two coordinates for collinear distance triples, including every collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

def lineSet : Set Triple := {s | OnLine s ∧ 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2}

lemma line_mem (hl : lineup Q) : distances Q ∈ lineSet :=
  ⟨line_distances hl,norm_nonneg _,norm_nonneg _,norm_nonneg _⟩

def code (s : Triple) : ℂ := ⟨s.1-s.2.2,s.2.1-s.2.2⟩

lemma code_cont : Continuous code := by
  have hs : Continuous (fun s : Triple => (s.1-s.2.2,s.2.1-s.2.2)) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp hs

def offset (z : ℂ) := max (-z.re-z.im) (max (z.re-z.im) (z.im-z.re))
def decode (z : ℂ) : Triple := (offset z+z.re,offset z+z.im,offset z)

lemma decode_cont : Continuous decode := by
  unfold decode offset
  fun_prop

lemma offset_eq (z : ℂ) :
    offset z = -z.re-z.im ∨ offset z = z.re-z.im ∨ offset z = z.im-z.re := by
  unfold offset
  rcases max_choice (-z.re-z.im) (max (z.re-z.im) (z.im-z.re)) with h|h
  · exact Or.inl h
  exact Or.inr ((max_choice _ _).imp h.trans h.trans)

theorem decode_mem (z : ℂ) : decode z ∈ lineSet := by
  have h₁ : -z.re-z.im ≤ offset z := le_max_left _ _
  have h₂ : z.re-z.im ≤ offset z := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : z.im-z.re ≤ offset z := (le_max_right _ _).trans (le_max_right _ _)
  change OnLine (decode z) ∧ 0 ≤ offset z+z.re ∧ 0 ≤ offset z+z.im ∧ 0 ≤ offset z
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  simp only [OnLine,decode]
  rcases offset_eq z with h|h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (.inr (by linarith))
  exact Or.inr (.inl (by linarith))

theorem decode_code {s : Triple} (h : s ∈ lineSet) : decode (code s) = s := by
  obtain ⟨hl,ha,hb,hc⟩ := h
  have he : offset (code s) = s.2.2 := by
    simp only [offset,code]
    exact le_antisymm (max_le (by rcases hl with h|h|h <;> linarith)
      (max_le (by rcases hl with h|h|h <;> linarith) (by rcases hl with h|h|h <;> linarith)))
      (by rcases hl with h|h|h <;> simp only [le_max_iff] <;> grind)
  simp [decode,he,show (code s).re = s.1-s.2.2 from rfl,
    show (code s).im = s.2.1-s.2.2 from rfl]

theorem code_decode (z : ℂ) : code (decode z) = z := by apply Complex.ext <;> simp [code,decode]

def linePlane : lineSet ≃ₜ ℂ where
  toFun s := code s.val
  invFun z := ⟨decode z,decode_mem z⟩
  left_inv s := Subtype.ext (decode_code s.property)
  right_inv := code_decode
  continuous_toFun := code_cont.comp continuous_subtype_val
  continuous_invFun := decode_cont.subtype_mk _

end ThreeBody.Release
