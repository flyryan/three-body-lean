module

public import ThreeBody.SpaceRarityDifferentiate

/-! # Two scalar tests on the solution curve -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Narrow

def Expr.scalar (a n t d : ℝ) : Expr → ℝ
  | .mean => a
  | .share => n
  | .time => t
  | .angle => d
  | .num i => i
  | .neg x => -(scalar a n t d x)
  | .add x y => scalar a n t d x + scalar a n t d y
  | .sub x y => scalar a n t d x - scalar a n t d y
  | .mul x y => scalar a n t d x * scalar a n t d y

lemma moving_val (k t : ℝ) (e : Expr) :
    (moving k t e).val=e.scalar (axis k t) (mate k t) t (k*t) := by
  unfold moving
  induction e <;> simp_all only [Expr.scalar,Expr.run,Row.neg,Row.add,Row.sub,Row.mul]

def eP4 (a N T : Expr) : Expr :=
  N*T*(15876 - 25900*T) + 1680*T + a*(15876 - 77700*T) - 276

def eP5 (a N T : Expr) : Expr :=
  N*T*(23100*T - 10032) - 4620*T + a*(10032 - 23100*T)

def eP6 (a N T D : Expr) : Expr :=
  5670*D + N*(6615*D*T - 2250*T) + a*(6615*D - 750) - 2250

def eP7 (a N T D : Expr) : Expr :=
  N*(-13230*D*T + 4500*T) + a*(13230*D - 4500) + 900

def eP8 (a N T D : Expr) : Expr :=
  D*(T*(4085553654000*T + 266330298780) + 4326098868) + N*(D*T*(T*(5860382100300 -
    21313482372000*T) + 212558382036) + N*(D*(T*T)*(T*(21302027838000*T - 8349437891340) +
    2908922250780) + N*(D*(T*T*T)*(T*(16323639696000*T - 31957670007900) + 7388747156700) +
    (T*T)*(T*(T*(T*(124488912611700 - 79773941110500*T) - 34217338264200) + 947268533250) +
    212160651300)) + T*(T*(T*(T*(69096922303500*T - 98282303044380) + 20564436339720) -
    1518085325250) + 180967621770)) + T*(T*(T*(24203301349500 - 15903304735500*T) - 3040976929536)
    + 127372494600) - 2185989390) + T*(T*(652211878500*T - 2133512215380) - 74307109968) +
    a*(D*(153134117136000*D*T + T*(-87760305360000*T - 62997847321500) + 212558382036) +
    N*(D*(-918804702816000*D*(T*T) + T*(T*(696368178324000*T + 674389971801000) + 7505374622760)) +
    N*(D*(1010685173097600*D*(T*T*T) + (T*T)*(T*(-1072085314154400*T - 601840859337900) -
    139131776857500)) + T*(T*(T*(T*(247231395765900*T + 262681209308700) + 187208363160000) +
    3112952148000) - 18340675257600)) + T*(T*(T*(-74380016529000*T - 340225592452200) -
    55139705744760) - 1972223390250) + 180967621770) + T*(T*(47061247041900 - 23890055962500*T) -
    1246949239536) + a*(D*(-918804702816000*D*T + T*(801228245454000*T + 187811495972100) +
    2908922250780) + N*(D*(3368950576992000*D*(T*T) + T*(T*(-3709648044648000*T - 1200661080664500) -
    139131776857500)) + T*(T*(T*(1488887495140500*T + 478911667279500) + 167419623735000) +
    2616431604750) + 212160651300) + T*(T*(-67232155126500*T - 190972730648700) + 13616642304720) +
    a*(D*(1010685173097600*D*T + T*(-1039438034762400*T - 165713037480900) + 7388747156700) +
    T*(T*(87683513544900*T + 236110869785700) - 27621091789200))))

def slide : Expr :=
  eP4 .mean .share .time * eP7 .mean .share .time .angle -
  eP5 .mean .share .time * eP6 .mean .share .time .angle

def rock : Expr := eP8 .mean .share .time .angle

lemma slide_val (a n t d : ℝ) :
    slide.scalar a n t d=swing a n t d := by
  unfold swing P4 P5 P6 P7
  rfl

set_option maxHeartbeats 700000 in
lemma rock_val (a n t d : ℝ) : rock.scalar a n t d=P8 a n t d := by
  simp only [P8,pow_succ,pow_zero,one_mul]
  rfl

lemma slide_eq (k t : ℝ) :
    (moving k t slide).val=swing (axis k t) (mate k t) t (k*t) := by
  rw [moving_val,slide_val]

lemma rock_eq (k t : ℝ) :
    (moving k t rock).val=P8 (axis k t) (mate k t) t (k*t) := by
  rw [moving_val,rock_val]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
