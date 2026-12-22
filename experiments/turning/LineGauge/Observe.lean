module

public import LineGauge.Force

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Axial

variable (A : Axes) (b : Switch)

lemma one (i j : Label) (z : i≠j) :
    rel A.X (transverse A b) i j=b.first (rel A.X A.T i j) := by
  have e:=sub_ne_zero.mpr (A.separate.injective.ne (Ne.symm z))
  simp only [rel,transverse,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Switch.first]
  field_simp
  ring

lemma two (i j : Label) (z : i≠j) :
    rel A.X (normal A b) i j=b.second (rel A.X A.T i j) (rel A.X A.Z i j) := by
  have e:=sub_ne_zero.mpr (A.separate.injective.ne (Ne.symm z))
  simp only [rel,normal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Switch.second]
  field_simp
  ring

lemma observe (f : Probe) :
    response A.mass A.X (transverse A b) (normal A b) f=A.ordered (b.pull f) := by
  funext i
  simp only [response,Axes.ordered,mean]
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : i=j
  · subst j
    simp [Strait.pull]
  rw [one A b i j z,two A b i j z]
  rfl

theorem board (a w : ℝ) :
    Board A.mass A.X (transverse A b) (normal A b) (b.onData (A.data a b.p w 0 1)) := by
  refine ⟨free A b,fun f i=>?_⟩
  rw [observe A b f]
  exact in_frame _ _ _ _

end Axial

end
end LineGauge
