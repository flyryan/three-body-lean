module

public import ThreeBody.SpaceRarityOptBox

/-! # Uniform radial secant bounds in the localized rectangle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}
open Rarity.Hull

def fScale : ℝ := 2268*2268
def gScale : ℝ := 11616*7082460*fScale

lemma fScale_pos : 0<fScale := by norm_num [fScale]
lemma gScale_pos : 0<gScale := by norm_num [gScale,fScale]
lemma unitF_ok : unitF.holds fScale := times_ok (num 2268) (num 2268)
lemma unitG_ok : unitG.holds gScale :=
  times_ok (times_ok (num 11616) (num 7082460)) unitF_ok

lemma r_box (hr : r∈Icc (94/100:ℝ) 1) : offsets.holds r := by
  norm_num [holds,band,Band.contains,Band.unit,offsets]
  constructor <;> linarith only [hr.1,hr.2]

lemma w_box (hw : w∈Icc (29/100:ℝ) (36/100)) : normals.holds w := by
  norm_num [holds,band,Band.contains,Band.unit,normals]
  constructor <;> linarith only [hw.1,hw.2]

lemma region_box (h : Hot t d) : timeset.holds t ∧ directions.holds d := by
  norm_num [holds,band,Band.contains,Band.unit,timeset,directions]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h.low,h.high,h.left,h.right]

lemma in_box (hr : r∈Icc (94/100:ℝ) 1) (hs : s∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (h : Hot t d) (k : Hot u v) (e : Expr) :
    Controls (eval e) (Jet.real r w t d e)
      (e.scalar r w u v) (e.scalar s w t d) (s-r) (u-t) (v-d) :=
  controls (r_box hr) (r_box hs) (w_box hw) (region_box h).1 (region_box h).2
    (region_box k).1 (region_box k).2 e

lemma eqn_slope (hr : r∈Icc (94/100:ℝ) 1) (hs : s∈Icc (94/100:ℝ) 1)
    (h : Hot t d) (hrs : r≤s) :
    firstForm s t d - firstForm r t d ≤ -(9*fScale)*(s-r) := by
  obtain ⟨b,hb,he⟩ := (in_box hr hs (w:=3/10) (by constructor <;> norm_num) h h eqn).vertical
  rw [Jet.val_real,eqn_value,eqn_value] at he
  have hf := eqn_bounds
  simp only [passesF,Bool.and_eq_true] at hf
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [(plus_ok hb (times_ok (num 9) unitF_ok)).below hf.1.1.1.1])
    (sub_nonneg.mpr hrs)

lemma env_slope (hr : r∈Icc (94/100:ℝ) 1) (hs : s∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (h : Hot t d) (hrs : r≤s) :
    0 ≤ secondForm s w t d - secondForm r w t d ∧
    secondForm s w t d - secondForm r w t d ≤ gScale/500*(s-r) := by
  obtain ⟨b,hb,he⟩ := (in_box hr hs hw h h env).vertical
  rw [Jet.val_real,env_value,env_value] at he
  have hf := env_bounds
  simp only [passesG,Bool.and_eq_true] at hf
  rw [he]
  have hp := sub_nonneg.mpr hrs
  exact ⟨mul_nonneg (hb.above hf.1.1.1.1.1).le hp,
    mul_le_mul_of_nonneg_right
      (by linarith only [(sub_ok (times_ok (num 500) hb) unitG_ok).below hf.1.1.1.1.2]) hp⟩

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
