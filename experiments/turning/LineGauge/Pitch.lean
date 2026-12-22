module

public import LineGauge.Shift

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

lemma project_mix (v : Row ℝ) :
    project r b e (mix (x r) (p • x r+d • chart b e) Z v) =
      v .first • triple 1 0 0 + v .second • triple p d 0 +
        v .third • project r b e Z := by
  have z : mix (x r) (p • x r+d • chart b e) Z v =
      v .first • x r + v .second • (p • x r+d • chart b e) + v .third • Z := by
    funext i;simp [mix,mul_comm,mul_add]
  rw [z,map_add,map_add,map_smul,map_smul,map_smul,project_x,along_x]

lemma compare (t : Trace m (x r) (p • x r+d • chart b e) Z s) (i j : ℕ) :
    project r b e (response m (x r) (p • x r+d • chart b e) Z
      (fun u v=>u^i*v^j)) =
      direct s i j .first • triple 1 0 0 + direct s i j .second • triple p d 0 +
      direct s i j .third • project r b e Z := by
  rw [←same,show (fun k=>response m (x r) (p • x r+d • chart b e) Z
      (fun u v=>u^i*v^j) k - response m (x r) (p • x r+d • chart b e) Z
      (fun u v=>u^i*v^j) 0) = mix _ _ _ (direct s i j) from
        funext (t.read _),project_mix]

lemma incidence (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    2*p*d*moment m r b e 1 0 .third+d^2*moment m r b e 2 0 .third=0 := by
  have eq:=compare t 2 0
  rw [square hr,map_add,map_add,map_smul,map_smul,map_smul,t.entry.level] at eq
  have v:=congrFun eq .third
  change (p^2 • moment m r b e 0 0 + (2*p*d) • moment m r b e 1 0 +
    d^2 • moment m r b e 2 0) .third = _ at v
  simpa [center t,triple] using v

lemma fixed_pitch (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s)
    (k : d = moment m r b e 1 0 .third) :
    p= -(moment m r b e 2 0 .third)/2 := by
  have h:=incidence hr t
  rw [←k] at h
  have nz : d ≠ 0 := k.symm ▸ nonzero hr t
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination h/2
end Rows

end
end LineGauge
