module

public import LineGauge.Moment

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

lemma affine (hr : 0<r) :
    response m (x r) (p • x r+d • chart b e) Z (fun u _=>u)=
      p • w m r b e 0 0+d • w m r b e 1 0 := by
  funext i
  simp only [response,w,mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases f : i=j
  · subst j;simp [Strait.pull]
  rw [ratio hr p d f]
  ring

lemma square (hr : 0<r) :
    response m (x r) (p • x r+d • chart b e) Z (fun u v=>u^2*v^0)=
      p^2 • w m r b e 0 0+(2*p*d) • w m r b e 1 0+d^2 • w m r b e 2 0 := by
  funext i
  simp only [response,w,mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases f : i=j
  · subst j;simp [Strait.pull]
  rw [ratio hr p d f]
  ring

lemma axis_coord (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    project r b e Z = p • triple (-1) 0 0 + d • moment m r b e 1 0 := by
  have f:=congrArg (project r b e) (first t).symm
  rw [same,affine hr,map_add,map_smul,map_smul] at f
  exact f.trans (by rw [←center t];rfl)

lemma nonzero (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    moment m r b e 1 0 .third ≠ 0 := by
  intro u
  apply t.independent
  rw [transversal,axis_coord hr t]
  simp [triple,u]

lemma along_x (p d : ℝ) :
    project r b e (p • x r+d • chart b e)=triple p d 0 := by
  have h : p • x r + d • chart b e=pack r b e (triple p d 0) := by
    funext i
    simp [pack,mix,triple,mul_comm]
  rw [h,read_pack]
end Rows

end
end LineGauge
