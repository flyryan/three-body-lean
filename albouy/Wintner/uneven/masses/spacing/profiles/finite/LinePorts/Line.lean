module

public import LinePorts.Coordinates

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


namespace Frame
variable (F : Frame)

lemma line (W : Col) (i : Label) :
    W i-W 0 = F.cx W * F.X i + F.cy W * F.Y i + F.cz W * F.Z i := by
  change _ = bracket F.Y F.Z W/F.det*_ + bracket F.Z F.X W/F.det*_ +
    bracket F.X F.Y W/F.det*_
  have h : F.det≠0:=F.good
  field_simp
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> simp only [det,bracket_eq,F.low,F.high,F.origin] <;> ring1

lemma based (W : Col) (e : W 0=0) :
    W = (F.cx W) • F.X + (F.cy W) • F.Y + (F.cz W) • F.Z := by
  funext i
  simpa only [e,sub_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using F.line W i

lemma edge (W : Col) (i j : Label) : W j-W i =
    F.cx W*(F.X j-F.X i) + F.cy W*(F.Y j-F.Y i) + F.cz W*(F.Z j-F.Z i) := by
  linear_combination F.line W j - F.line W i

/-- For each distinct pair of labels we measure the two relative slopes. -/
def slope (W : Col) (i j : Label) := (W j-W i)/(F.X j-F.X i)

lemma slope_eq (W : Col) {i j : Label} (h : i ≠ j) :
    F.slope W i j = F.cx W + F.slope F.Y i j * F.cy W +
      F.slope F.Z i j * F.cz W := by
  have p := sub_ne_zero.mpr (F.inj.ne h.symm)
  unfold slope
  field_simp
  linear_combination F.edge W i j

end Frame

end

end LinePorts
