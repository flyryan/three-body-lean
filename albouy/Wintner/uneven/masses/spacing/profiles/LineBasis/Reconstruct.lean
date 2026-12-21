module

public import LineBasis.Axes

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

variable (A)
lemma line (y : Label→ℝ) (i : Label) :
    y i-y 0=A.X i*A.column y .first + A.T i*A.column y .second+
      A.Z i*A.column y .third := by
  have p : A.det≠0:=A.free
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [X,T,Z,LineGuard.sites,EqualStep.shape,rest,lead,column,triple,
      Matrix.cons_val] <;> field_simp <;> unfold det <;> ring

lemma edge (y : Label→ℝ) (i j : Label) :
    y j-y i=(A.X j-A.X i)*A.column y .first +
      (A.T j-A.T i)*A.column y .second+(A.Z j-A.Z i)*A.column y .third := by
  linear_combination A.line y j-A.line y i

lemma relative (y : Label→ℝ) (i j : Label) :
    y j-y i=(A.X j-A.X i)*
      lin (A.column y) (rel A.X A.T i j) (rel A.X A.Z i j) := by
  by_cases e : i=j
  · simp [e]
  have h:=sub_ne_zero.mpr (A.separate.injective.ne (Ne.symm e))
  rw [A.edge y,lin,rel,rel]
  field_simp

set_option maxHeartbeats 1600000 in
lemma volume_map (x y z : Label→ℝ) :
    volume (A.column x) (A.column y) (A.column z) =
    1/(2*A.det)*LineGuard.bracket x y z := by
  simp only [volume,column,triple,lead,rest,LineGuard.bracket_eq]
  have e : A.det≠0:=A.free
  field_simp
  unfold det
  ring
end Axes

end LineBasis
