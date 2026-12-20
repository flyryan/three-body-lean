import PoleChartRegion
import FrameLevel

/-! Centered Jacobi coordinates in the physical phase conventions. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


def δ := p.m.m₃ / p.m.mass
def ξ := p.M / p.m.mass

def pair (x y : V ℝ) : RealPhase.Point := pack x (y - p.α • x)
def triple (x y : V ℝ) : RealPhase.Triple :=
  ⟨(-p.δ) • y - p.β • x, (-p.δ) • y + p.α • x, p.ξ • y⟩

def xRead (q : RealPhase.Point) := RealPhase.edgeAt q .x
def yRead (q : RealPhase.Point) := RealPhase.edgeAt q .y + p.α • xRead q

theorem unpack (x y : V ℝ) : xRead (p.pair x y) = x ∧ p.yRead (p.pair x y) = y := by
  have f : xRead (p.pair x y) = x := funext fun _ => RealPhase.at_x _ _
  have g : RealPhase.edgeAt (p.pair x y) .y = y - p.α • x :=
    funext fun _ => RealPhase.at_y _ _
  exact ⟨f,by rw [yRead,f,g,sub_add_cancel]⟩

theorem repack (q : RealPhase.Point) : p.pair (xRead q) (p.yRead q) = q := by
  rw [pair,yRead,add_sub_cancel_right]
  ext i
  cases i with
  | inl i => exact RealPhase.at_x _ _
  | inr i => exact RealPhase.at_y _ _

lemma masses : p.ξ + p.δ = 1 := by
  rw [ξ,δ,←add_div]
  exact div_self p.m.mass_pos.ne'

variable {x y : V ℝ}
theorem first : (p.triple x y).b - (p.triple x y).a = x := by
  change _ + p.α • x - (_ - p.β • x) = x
  rw [show (-p.δ) • y + p.α • x - ((-p.δ) • y - p.β • x) =
      p.α • x + p.β • x from by abel, ←add_smul,p.shares,one_smul]

theorem second : (p.triple x y).c - (p.triple x y).b = y - p.α • x := by
  change p.ξ • y - ((-p.δ) • y + p.α • x) = _
  rw [neg_smul,← sub_sub,sub_neg_eq_add,← add_smul,p.masses,one_smul]

theorem third : (p.triple x y).c - (p.triple x y).a = y + p.β • x := by
  change p.ξ • y - ((-p.δ) • y - p.β • x) = _
  rw [neg_smul,show p.ξ • y - (-(p.δ • y) - p.β • x) =
    (p.ξ • y+p.δ • y) + p.β • x from by abel,←add_smul,p.masses,one_smul]

end
end Three.PoleChart.Site
