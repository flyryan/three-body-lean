module

public import LinePorts.Moments

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


namespace Frame
variable (F : Frame)

def params (m : Col) : LineScale.Params ℝ :=
  let G:=gravity m F.X F.Z
  let A:=pair m F.X F.Y F.Y
  let B:=pair m F.X F.Y F.Z
  let L:=pair m F.X F.Z F.Z
  ⟨-F.cz G,-F.cy G,0,F.cx G,F.cy A,F.cz B,F.cy B,F.cy L,F.cz L⟩

end Frame

structure Chart (F : Frame) (m : Col) : Prop where
  pos : ∀ i,0<m i
  inward : gravity m F.X F.X = -F.X
  width : gravity m F.X F.Y = F.Z
  flat : F.cz (pair m F.X F.Y F.Y)=0

namespace Chart
variable {F : Frame} {m : Col}

theorem data (h : Chart F m) : Data (F.params m) (F.table m) := by
  constructor <;>
    simp only [Frame.table,Frame.params,F.zeroth m F.x0,F.zeroth m F.y0,F.zeroth m F.z0,
      F.first m F.x0,F.first m F.y0,F.first m F.z0,F.second m F.y0,F.second m F.z0,
      h.inward,h.width,h.flat,map_neg,F.cxX,F.cxZ,F.cyX,F.cyZ,F.czX,F.czZ,neg_neg,neg_zero]

lemma next (F : Frame) (m : Col) :
    gravity m F.X F.Z =
      (F.params m).b • F.X + (-(F.params m).n) • F.Y + (-(F.params m).k) • F.Z := by
  simp only [Frame.params,neg_neg]
  exact F.based _ (act_fix ..)

lemma square (h : Chart F m) :
    pair m F.X F.Y F.Y = F.cx (pair m F.X F.Y F.Y) • F.X + (F.params m).a • F.Y := by
  have u:=F.based (pair m F.X F.Y F.Y) (act_fix ..)
  rw [h.flat,zero_smul,add_zero] at u
  exact u

lemma mixed (F : Frame) (m : Col) :
    pair m F.X F.Y F.Z = F.cx (pair m F.X F.Y F.Z) • F.X +
      (F.params m).p • F.Y + (F.params m).d • F.Z := F.based _ (act_fix ..)

lemma last (F : Frame) (m : Col) :
    pair m F.X F.Z F.Z = F.cx (pair m F.X F.Z F.Z) • F.X +
      (F.params m).l • F.Y + (F.params m).e • F.Z := F.based _ (act_fix ..)

end Chart

#print axioms Chart.data

end

end LinePorts
