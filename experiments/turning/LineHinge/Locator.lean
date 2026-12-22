module

public import LineHinge.Special

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LinePack
open EqualStep.Pack (Site)
variable {s : Site} {K : Type} [Field K] {X : List K}
def poly (t : Cell s) :=
  let x:=t*(t-scalar s 1)*(t-scalar s 2)*(t-scalar s 35)
  repeatMul (scalar s 1) x 8

lemma poly_test {t : Cell s} {u : K} (a : Sound X t u) :
    Sound X (poly t) ((u*(u-1)*(u-2)*(u-35))^8) := by
  have k (z : ℤ) : Sound X (scalar s z) (z:K) :=const s X z
  have r:=((a.mul (a.sub (k 1))).mul (a.sub (k 2))).mul (a.sub (k 35))
  have q:=lift_pow (link s X) (a:=scalar s 1) (c:=(1:K)) sound_one r 8
  apply LinePack.Sound.congr q
  simp only [times_eq,Int.cast_one,Int.cast_ofNat]

end

end LineHinge
