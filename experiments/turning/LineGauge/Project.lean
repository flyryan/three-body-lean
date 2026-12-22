module

public import LineGauge.Rows

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows

variable (r : ℝ) (b : Bool) (e : ℝ)

def along (W : List4) := (W 1-W 0+(W 3-W 2))/2
def rise (W : List4) := W 2-W 1-r*along W
def slope (W : List4) := (W 1-W 0-(W 3-W 2))/2

def coords (W : List4) : Row ℝ :=
  if b then triple (along W) (slope W) (rise r W)
  else triple (along W) (rise r W) (slope W-e*rise r W)

def project : List4 →ₗ[ℝ] Row ℝ where
  toFun:=coords r b e
  map_add' A B := by
    funext j
    cases b <;> cases j <;> simp [coords,triple,rise,along,slope] <;> ring
  map_smul' c A := by
    funext j
    cases b <;> cases j <;> simp [coords,triple,rise,along,slope] <;> ring

def pack (w : Row ℝ) := mix (x r) (chart b e) (rest b) w

lemma read_pack (w : Row ℝ) : project r b e (pack r b e w)=w := by
  change coords r b e (pack r b e w)=w
  funext j
  cases b <;> cases j <;>
    simp [coords,triple,rise,along,slope,pack,mix,chart,rest,x,step,middle] <;> ring

lemma reconstruct (W : List4) :
    pack r b e (project r b e W)=fun i=>W i-W 0 := by
  change pack r b e (coords r b e W)=_
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [coords,triple,rise,along,slope,pack,mix,chart,rest,x,step,middle] <;> ring

lemma same (W : List4) :
    project r b e (fun i=>W i-W 0)=project r b e W := by
  rw [←reconstruct r b e W,read_pack]

lemma transversal (p d : ℝ) (Z : List4) :
    bracket (x r) (p • x r+d • chart b e) Z =
      (if b then 2 else -2)*d*project r b e Z .third := by
  change _ = _ * coords r b e Z .third
  rw [bracket_eq]
  cases b <;>
    simp [coords,triple,rise,along,slope,chart,x,step,middle] <;> ring

end Rows

end
end LineGauge
