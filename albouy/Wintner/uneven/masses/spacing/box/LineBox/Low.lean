module

public import LineBox.Gravity

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {μ X T U : Vec Ball} {m Y D E : Vec ℝ} {l : Ball} {L : ℝ}

def minorP (μ X T : Vec Ball) := triple X T (normal μ X T)
def minorJ (μ X T : Vec Ball) := triple X T (mixed μ X T T)/count 8
def traceRatio (μ X : Vec Ball) (l : Ball) :=
  (count 7*(trace μ X+l)+count 37*l)/count 60
def minorG (μ X : Vec Ball) (l : Ball) (T : Vec Ball) :=
  let D:=tangentBox μ X l T
  let U:=mixed μ X T T;
  -(triple X T (tangentBox μ X l U))/count 96 +
    triple X T (mixed μ X T D)/count 20 + triple X D U/count 16 -
    traceRatio μ X l * minorJ μ X T

lemma cover2 : Covers (count 2) 2 := by simpa only [Nat.cast_ofNat] using Covers.nat 2
lemma cover4 : Covers (count 4) 4 := by simpa only [Nat.cast_ofNat] using Covers.nat 4
lemma cover7 : Covers (count 7) 7 := by simpa only [Nat.cast_ofNat] using Covers.nat 7
lemma cover8 : Covers (count 8) 8 := by simpa only [Nat.cast_ofNat] using Covers.nat 8
lemma cover16 : Covers (count 16) 16 := by simpa only [Nat.cast_ofNat] using Covers.nat 16
lemma cover20 : Covers (count 20) 20 := by simpa only [Nat.cast_ofNat] using Covers.nat 20
lemma cover37 : Covers (count 37) 37 := by simpa only [Nat.cast_ofNat] using Covers.nat 37
lemma cover60 : Covers (count 60) 60 := by simpa only [Nat.cast_ofNat] using Covers.nat 60
lemma cover96 : Covers (count 96) 96 := by simpa only [Nat.cast_ofNat] using Covers.nat 96
lemma cover195 : Covers (count 195) 195 := by simpa only [Nat.cast_ofNat] using Covers.nat 195

lemma Matches.first (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (t : Matches T D) :
    Covers (minorP μ X T) (bend Y D (LineGuard.gravity m Y)) :=
  x.volume t (a.gravity x h t)

lemma Matches.second (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (t : Matches T D) :
    Covers (minorJ μ X T) (knot Y D (pair m Y)) :=
  (x.volume t (a.mixed x h t t)).div cover8

lemma Matches.multiplier (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (b : Covers l L) :
    Covers (traceRatio μ X l) (ratio (LineGuard.gravity m Y) L) :=
  ((cover7.mul ((a.trace x h).add b)).add (cover37.mul b)).div cover60

lemma Matches.third (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (b : Covers l L) (t : Matches T D) :
    Covers (minorG μ X l T) (obstruction Y D (LineGuard.gravity m Y) (pair m Y) L) :=
  let u:=a.mixed x h t t
  let v:=a.tangent x h b t
  ((((x.volume t (a.tangent x h b u)).opp.div cover96).add
    ((x.volume t (a.mixed x h t v)).div cover20)).add
    ((x.volume v u).div cover16)).sub ((a.multiplier x h b).mul (a.second x h t))

end LineBox
