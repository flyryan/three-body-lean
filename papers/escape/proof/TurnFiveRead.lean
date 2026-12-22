import TurnFiveMatrix

/-! The limiting two-by-two system, with the quadratic forcing separated. -/
namespace Three.TurnFive
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnLeading
variable {W : E} {i j l o : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "Atz" => L z w b
local notation "tz" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h)
  (g : Value P w 0) (p : Value P (ratio (logD D z) w) 5) (k : Value P (L z w b) (8/3))
local notation "xx" => Atz - 8/3
local notation "yy" => pt - 5
include v


omit v [CharZero E] in
theorem trivial (lo : 0<q) (hi : q<(3:ℚ))
    (r : (q:K)*i=6*i+8/3*j) (s : -8/3*((q:K)*j)=40/3*j+15*i) :
    i=0 ∧ j=0 := by
  have h : q^2-q-15<0 := by nlinarith
  have n : (q:K)^2-q-15 ≠ 0 := by exact_mod_cast h.ne
  have x : i=0 := (mul_eq_zero.mp (show ((q:K)^2-q-15)*i=0 by
    linear_combination ((q:K)+5)*r-s)).resolve_left n
  exact ⟨x, by rw [x] at r;linear_combination -3/8*r⟩

include g p k in
theorem read (s : Read P Hz W (xx) l i) (d : Read P Hz W (yy) l j)
    (r : Value P (z^2/W) o) :
    l*i=6*i+8/3*j ∧ -8/3*(l*j)=40/3*j+15*i+(e-40/3)*o := by
  have eight : Value P 8 (8:K):=by simpa using P.nat 8
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have three : Value P 3 (3:K):=by simpa using P.nat 3
  have four : Value P 4 (4:K):=by simpa using P.nat 4
  have forty : Value P 40 (40:K):=by simpa using P.nat 40
  have a₁:=eight.div three (by norm_num)
  have m:=TurnZero.gap v
  have c:=v.data.vanish
  have D₀: Value P (rhs tz w) 1 := by simpa [rhs] using P.one.sub ((spin_at v).mul g)
  have D₁: Value P (rhs (P.i T) w) 1 := by simpa [rhs] using P.one.sub ((P.const T).mul g)
  have f:=row s d.val r P.one (P.one.add p) a₁ ((two.mul c).mul D₀) (first v)
  have b₁:= (eight.mul m).sub (a₁.mul ((m.mul (p.add four)).add P.one))
  have b₂:= ((m.mul ((p.pow 2).sub p)).add p).neg
  have b₃:= ((c.pow 2).mul D₁).sub ((m.mul p).mul D₀)
  have f₁:=row d s.val r (k.mul m) b₁ b₂ (((P.const e).sub
     (forty.div three (by norm_num))).add (c.mul b₃)) (second v)
  constructor
  · linear_combination f
  · linear_combination f₁

end
end Three.TurnFive
