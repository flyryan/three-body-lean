module

public import LineChart.Physical

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

/-! A chart with transverse column Y rather than c Y. This keeps the
parameter of a regular direction when c tends to zero at a symmetric site. -/

namespace Frame
variable {F : Frame} {t m : ℝ}

def levelSize (F : Frame) (t m : ℝ) := m*F.c t*F.D t

namespace Good
variable (h : F.Good t m)

include h in
lemma level_ne : F.levelSize t m ≠ 0 :=
  mul_ne_zero (mul_ne_zero h.scalar h.amplitude) h.node

def pivot : Axes where
  mass := m • F.N t
  u := F.u
  v := F.v
  δ := 1
  t := t
  d := 0
  e := F.levelSize t m
  rate := m*F.L t
  left := F.first
  right := F.last
  free := by rw [mul_zero,sub_zero,one_mul];exact h.level_ne

lemma pivot_central : Balanced h.pivot.mass F.u F.v h.pivot.rate := h.central

lemma pivot_first : h.pivot.T=Y t := rfl

lemma pivot_last (i : Label) : h.pivot.Z i=F.levelSize t m*W i := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [pivot,Axes.Z,W,EqualStep.shape]

lemma pivot_rel (i j : Label) :
    Beam.rel h.pivot.X h.pivot.Z i j=F.levelSize t m*Beam.rel F.X W i j := by
  simp only [Beam.rel,h.pivot_last,show h.pivot.X=F.X from rfl]
  ring

lemma pivot_mass (i j : Label) :
    Strait.pull h.pivot.mass h.pivot.X i j=m*Strait.pull (F.N t) F.X i j :=
  h.mass i j

lemma pivot_measure (i j : ℕ) (a : Slot) :
    h.pivot.sample i j a =
      m*(F.levelSize t m)^j * h.pivot.column (F.raw t i j) a := by
  have e : (Strait.mean h.pivot.mass h.pivot.X fun r s=>
        (Beam.rel h.pivot.X h.pivot.T r s)^i*(Beam.rel h.pivot.X h.pivot.Z r s)^j) =
        (m*(F.levelSize t m)^j) • F.raw t i j := by
    funext r
    simp only [Strait.mean,raw,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro s _
    rw [h.pivot_mass,h.pivot_rel,h.pivot_first,show h.pivot.X=F.X from rfl,mul_pow]
    ring
  rw [Axes.sample,e]
  exact map_smul (h.pivot.view a) _ _

end Good
end Frame

end

end LineChart
