module

public import LineBasis.Damping

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

open LineGuard
abbrev M (A : Axes) := gravity A.mass A.X

lemma column_sub (x y : Label → ℝ) :
    A.column (x-y)=A.column x-A.column y := by
  funext i
  exact map_sub (A.view i) x y

lemma raw (y : Label → ℝ) :
    A.column (A.M y)=A.column (accel A.mass (baseEdges A.X) y) := by
  change A.column (accel A.mass (baseEdges A.X) y -
    (fun _=>accel A.mass (baseEdges A.X) y 0))=_
  rw [column_sub,A.common,sub_zero]

lemma sample0 :
    A.sample 0 0=A.column (A.M A.X) := by
  rw [raw]
  unfold sample
  apply congrArg A.column
  funext i
  simp only [Strait.mean,Strait.pull,pow_zero,mul_one,accel,baseEdges]

lemma read_linear (A : Axes) (y : Label→ℝ) :
    A.column (A.M y)=A.column (Strait.mean A.mass A.X (rel A.X y)) := by
  rw [raw]
  congr 1
  funext i
  unfold accel Strait.mean
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h,Strait.pull]
  have f:=sub_ne_zero.mpr (A.separate.injective.ne (Ne.symm h))
  unfold baseEdges Strait.pull rel
  field_simp

lemma sample1 : A.sample 1 0=A.column (A.M A.T) := by
  simp only [A.read_linear,sample,pow_one,pow_zero,mul_one]

lemma sampleZ : A.sample 0 1=A.column (A.M A.Z) := by
  simp only [A.read_linear,sample,pow_one,pow_zero,one_mul]

lemma central (h : Balanced A.mass A.u A.v A.rate) :
    A.sample 0 0=triple (-A.rate) 0 0 := by
  rw [sample0,show A.M A.X=(-A.rate) • A.X from h.grav,multiply,A.X_col]
  funext i
  cases i <;> simp [triple]

lemma cofactor (y : Label → ℝ) :
    A.column y .third = 1/(2*A.det)*bracket A.X A.T y := by
  rw [←A.volume_map,A.X_col,A.T_col]
  simp [LineJet.volume,triple]
end Axes

end LineBasis
