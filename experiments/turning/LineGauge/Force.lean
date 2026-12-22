module

public import LineApex.Apply
public import LineAdapt.Physical

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

/-! Recover the force measurements on actual label columns.
The observation is allowed to be any function of the two edge slopes. -/

abbrev List4 := Label → ℝ
abbrev Probe := ℝ → ℝ → ℝ

def response (m X Y Z : List4) (f : Probe) : List4 :=
  mean m X (fun i j => f (rel X Y i j) (rel X Z i j))

def mix (X Y Z : List4) (r : LineJet.Row ℝ) : List4 :=
  fun i => X i*r .first+Y i*r .second+Z i*r .third

structure Board (m X Y Z : List4) (s : Data) : Prop where
  independent : bracket X Y Z ≠ 0
  read : ∀ f i, response m X Y Z f i-response m X Y Z f 0 =
    mix X Y Z (fun c=>s.obs c f) i

structure Trace (m X Y Z : List4) (s : Data) : Prop extends Board m X Y Z s where
  normalized : s.rate = 1
  entry : Entry s
  first : s.wide = 1
  nonzero : s.a ≠ 0
  series : ∃ x, Law s x

namespace Trace
variable {m X Y Z : List4} {s : Data}

lemma tests (h : Trace m X Y Z s) :
    LineApex.Tests (LineRibbon.lift s 1) (LineApex.readings s) := by
  obtain ⟨_,w⟩:=h.series
  exact LineApex.tests h.entry w h.nonzero (by rw [h.first]; exact one_ne_zero)

end Trace

namespace Axial
variable (A : Axes) (b : Switch)

def transverse := b.p • A.X + A.T
def normal := b.a • A.X + b.v • A.T + A.Z

lemma in_frame (y : List4) (i : Label) :
    y i-y 0=mix A.X (transverse A b) (normal A b) (b.matrix (A.column y)) i := by
  rw [A.line]
  change _ = mix _ _ _ (b.action _) _
  simp only [mix,transverse,normal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Switch.action,triple]
  ring

lemma free : bracket A.X (transverse A b) (normal A b) ≠ 0 := by
  have w:=A.volume_map A.X (transverse A b) (normal A b)
  rw [A.X_col,transverse,normal,A.linearity,A.T_col,show b.a • A.X+b.v • A.T+A.Z=b.a • A.X+(b.v • A.T+A.Z) from add_assoc _ _ _,
    A.linearity,A.linearity,A.X_col,A.T_col,A.Z_col] at w
  intro h
  unfold transverse normal at h
  rw [add_assoc] at h
  rw [h,mul_zero] at w
  simp [LineJet.volume,triple] at w
end Axial

end
end LineGauge
