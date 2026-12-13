module

public import ThreeBody.FlatOrder

/-! # Three disjoint closed edges of the punctured shape disk -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable {i j : Middle} {z : shapes}

def interval : Middle → Set ℝ
  | .one => Iio (-1)
  | .two => Ioi 0
  | .three => Ioo (-1) 0

lemma real_mem (r : ℝ) : (r : ℂ) ∈ shapes ↔ r ≠ 0 ∧ r ≠ -1 := by
  simp [shapes,← Complex.ofReal_one,← Complex.ofReal_neg,Complex.ofReal_inj]

lemma real_side {r : ℝ} (hr : r ≠ 0 ∧ r ≠ -1) (j : Middle) :
    between j (sides r) ↔ r ∈ interval j := by
  have he : sides r = (1,|r|,|1+r|) := by
    simp only [sides,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  rw [he]
  cases j <;> simp only [interval,between,mem_Iio,mem_Ioi,mem_Ioo,abs_eq_max_neg,max_def] <;>
    grind

lemma interval_ordinary (h : r ∈ interval j) : (r : ℂ) ∈ shapes := by
  rw [real_mem]
  cases j <;> simp only [interval,mem_Iio,mem_Ioi,mem_Ioo] at h <;> grind

def edgePoint (j : Middle) (r : interval j) : shapes := ⟨_,interval_ordinary r.property⟩

lemma between_closed (j : Middle) : IsClosed {s | between j s} := by
  cases j <;> simp only [between] <;> apply isClosed_eq <;> fun_prop

theorem edge_range (j : Middle) :
    range (edgePoint j) = {z : shapes | z.val.im = 0 ∧ between j (sides z.val)} := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨rfl,(real_side ((real_mem _).mp (interval_ordinary r.property)) j).mpr r.property⟩
  rintro ⟨h,hb⟩
  have hz : (z.val.re : ℂ) = z.val := by apply Complex.ext <;> simp [h]
  have hr := (real_mem z.val.re).mp (hz.symm ▸ z.property)
  have hi := (real_side hr j).mp (by rw [hz];exact hb)
  exact ⟨⟨_,hi⟩,Subtype.ext hz⟩

theorem edge_embedding (j : Middle) : IsClosedEmbedding (edgePoint j) := by
  constructor
  · have hc : Continuous (edgePoint j) :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    exact IsEmbedding.of_comp hc (Complex.continuous_re.comp continuous_subtype_val)
      IsEmbedding.subtypeVal
  rw [edge_range]
  exact (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const).inter
    ((between_closed j).preimage (sides_cont.comp continuous_subtype_val))

lemma covers (hz : z.val.im = 0) : ∃ j, z ∈ range (edgePoint j) := by
  have he : (z.val.re : ℂ) = z.val := by apply Complex.ext <;> simp [hz]
  have hr := (real_mem z.val.re).mp (he.symm ▸ z.property)
  have ha : z.val.re ∈ interval .one ∨ z.val.re ∈ interval .two ∨
      z.val.re ∈ interval .three := by
    simp only [interval,mem_Iio,mem_Ioi,mem_Ioo]
    grind
  rcases ha with h|h|h
  · exact ⟨_,⟨_,h⟩,Subtype.ext he⟩
  · exact ⟨_,⟨_,h⟩,Subtype.ext he⟩
  exact ⟨_,⟨_,h⟩,Subtype.ext he⟩

end Edge

end ThreeBody.Release
