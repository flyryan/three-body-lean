module

public import LineChart.Division

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! A denominator-free choice of transverse scale. The third
basis column absorbs the second-moment obstruction. -/
open LineJet

namespace Frame
variable {F : Frame} {t m : ℝ}

structure Good (F : Frame) (t m : ℝ) : Prop where
  node : F.D t ≠ 0
  amplitude : F.c t ≠ 0
  scalar : m ≠ 0

def liftSize (F : Frame) (t m : ℝ) := m*F.c t^3*F.D t

namespace Good
variable (h : F.Good t m)

include h in
lemma high_ne : F.liftSize t m ≠ 0 :=
  mul_ne_zero (mul_ne_zero h.scalar (pow_ne_zero _ h.amplitude)) h.node

def axes : Axes where
  mass := m • F.N t
  u := F.u
  v := F.v
  δ := F.c t
  t := F.c t*t
  d := 0
  e := F.liftSize t m
  rate := m*F.L t
  left := F.first
  right := F.last
  free := by rw [mul_zero,sub_zero];exact mul_ne_zero h.amplitude h.high_ne

lemma central : Balanced h.axes.mass F.u F.v h.axes.rate := by
  convert F.central (m*F.H t) (m*F.L t) using 1 <;> try rfl
  funext i
  simp only [axes,N,Pi.smul_apply,smul_eq_mul]
  ring

lemma first_column (i : Label) : h.axes.T i=F.c t * Y t i := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [axes,Axes.T,Y,EqualStep.shape]

lemma last_column (i : Label) : h.axes.Z i=F.liftSize t m*W i := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [axes,Axes.Z,W,EqualStep.shape]

lemma rel_first (i j : Label) :
    Beam.rel h.axes.X h.axes.T i j=F.c t*Beam.rel F.X (Y t) i j := by
  simp only [Beam.rel,h.first_column,show h.axes.X=F.X from rfl]
  ring

lemma rel_last (i j : Label) :
    Beam.rel h.axes.X h.axes.Z i j=F.liftSize t m*Beam.rel F.X W i j := by
  simp only [Beam.rel,h.last_column,show h.axes.X=F.X from rfl]
  ring

lemma mass (i j : Label) :
    Strait.pull h.axes.mass h.axes.X i j=m*Strait.pull (F.N t) F.X i j := by
  change m*F.N t j*(|F.X j-F.X i|⁻¹)^3*(F.X j-F.X i)=_
  unfold Strait.pull
  ring

lemma measure (i j : ℕ) (a : Slot) :
    h.axes.sample i j a =
      m*F.c t^i*(F.liftSize t m)^j * h.axes.column (F.raw t i j) a := by
  have e : (Strait.mean h.axes.mass h.axes.X fun r s=>
        (Beam.rel h.axes.X h.axes.T r s)^i*(Beam.rel h.axes.X h.axes.Z r s)^j) =
        (m*F.c t^i*(F.liftSize t m)^j) • F.raw t i j := by
    funext r
    simp only [Strait.mean,raw,Pi.smul_apply,smul_eq_mul,mul_sum,h.mass,h.rel_first,h.rel_last]
    apply sum_congr rfl
    intro s _
    simp only [mul_pow]
    ring
  rw [Axes.sample,e]
  exact map_smul (h.axes.view a) _ _

end Good

end Frame

end

end LineChart
