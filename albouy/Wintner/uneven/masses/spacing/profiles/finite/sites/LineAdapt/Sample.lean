module

public import LineAdapt.Plane

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Four (Label)
open LineBasis (Axes)
open LineGuard

namespace Site
variable (S : Site) {d e : ℝ} (a : d≠0) (k : e≠0)

lemma read (i j : ℕ) :
    (S.plane d e a k).sample i j =
      (d^i*e^j) • triple (S.raw.raw i j .first)
        (S.raw.raw i j .second/d) (S.raw.raw i j .third/e) := by
  let M:=S.plane d e a k
  change M.column (Strait.mean S.m S.G.X fun r s=>
    (Beam.rel S.G.X M.T r s)^i*(Beam.rel S.G.X M.Z r s)^j)=_
  rw [S.load a k,M.multiply,S.column a k]
  rfl

lemma unit_read (i j : ℕ) :
    (S.plane 1 1 one_ne_zero one_ne_zero).sample i j=S.raw.raw i j := by
  rw [read]
  funext c
  cases c <;> simp [triple]

lemma expanded (p : S.raw.P≠0) (i j : ℕ) :
    (S.plane d (d*S.raw.P) a (mul_ne_zero a p)).sample i j=normal S.raw d i j := by
  rw [read]
  funext c
  cases c <;> simp only [normal,Pi.smul_apply,smul_eq_mul,triple,pow_add,mul_pow] <;> ring

lemma moment_sq (M : Axes) :
    M.sample 2 0=M.column (pair M.mass M.X M.T M.T) := by
  rw [←warp_x]
  simp only [Axes.sample,pow_zero,mul_one]
  let E:=accel M.mass (warp M.X M.T) M.X
  have w : M.column (act M.mass (warp M.X M.T) M.X)=M.column E := by
    change M.column (E-(fun _=>E 0))=_
    rw [M.column_sub,M.common,sub_zero]
  rw [w]
  apply congrArg M.column
  funext i
  unfold Strait.mean E accel
  apply Finset.sum_congr rfl
  intro j _
  unfold Strait.pull warp baseEdges Beam.rel
  ring

lemma bend_read :
    bend S.G.X (arm S.b S.t) (gravity S.m S.G.X)=2*S.raw.P := by
  let M:=S.plane 1 1 one_ne_zero one_ne_zero
  have h:=S.unit_read 1 0
  rw [Axes.sample1] at h
  have y : M.det=1:=by rw [det,one_mul]
  have z : M.T=arm S.b S.t :=by rw [axis_one,one_smul]
  have r:=M.cofactor (M.M M.T)
  change M.column (M.M M.T)=_ at h
  rw [h,y,z] at r
  change S.raw.P=1/(2*1)*bend S.G.X (arm S.b S.t) (gravity S.m S.G.X) at r
  linear_combination -2*r

end Site

end

end LineAdapt
