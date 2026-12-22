import TurnRejectLinear

/-! The quadratic forcing has no hidden linear correction. -/
namespace Three.TurnReject
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnProduct TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "wt" => w/z^2
local notation "at₁" => b*w
local notation "X" => (b*w-1/2)
local notation "Y" => (pt-2)
local notation "D₀" => supply z (P.i T) (P.i S) w
local notation "d₀" => (8*z + spinBack z (P.i T) (P.i S)*wt)
local notation "G₀" => (at₁*(pt^2+2*pt)-pt*D₀-pt*d₀+P.i e*z-P.i T*wt)
open TurnVoid
local notation "C₀" => ((24-2*pt)*(spinBack z (P.i T) (P.i S)*wt)+2*at₁*(pt^2+2*pt)-2*pt*D₀-2*P.i T*wt)
local notation "R₀" => (12*X+Y)
include v


omit [CharZero E] in
theorem leading (p : Flat P z pt 2) (u : Flat P z at₁ (1/2)) (k : Flat P z wt a) :
    Flat P z C₀ (18*T*a+4) := by
  have two : Flat P z 2 (2:K):=by simpa [map_ofNat] using Flat.const P z 2
  have n : Flat P z 24 (24:K):=by simpa [map_ofNat] using Flat.const P z 24
  have l := Flat.small v.data (d_at v (k.value v.data)).reg
  have d : Flat P z D₀ 1:=by
    rw [source_row v,mul_comm _ (z^2)]
    simpa using (Flat.const P z 1).sub l
  have f:=((n.sub (two.mul p)).mul ((spin_flat v).mul k)).add
    ((two.mul u).mul (p.sq.add (two.mul p)))
  convert (f.sub ((two.mul p).mul d)).sub ((two.mul (Flat.const P z T)).mul k) using 1
  ring

omit v [CharZero K] [CharZero E] in
theorem tiny (d : Data P H z) (f : Flat P z x 0) (g : Flat P z y 0) :
    Value P (x*y/z^3) 0 := by
  have l:=f.first d
  have k:=g.cmp.diff
  rw [map_zero,sub_zero] at l k
  convert small_product l k using 1
  field_simp [d.nz]

end
end Three.TurnReject
