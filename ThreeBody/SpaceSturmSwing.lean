module

public import ThreeBody.SpaceSturmBase

/-! # Residue evaluation of the slope correction -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue
variable {p : Row} {x : ℝ}

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def part9 (a N T : Residue p) : Residue p :=
  N*a*(742427014329000*T - 167353713727200) + N*(N*T*(247475671443000*T - 167353713727200) -
    26661743608500*T + 3746316794220)

lemma part9_ok (h : x∈Row.zeros p) (a N T : Residue p) :
    read x (part9 a N T) = Narrow.P9 (read x a) (read x N) (read x T) := by
  unfold part9 Narrow.P9
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

def part10 (a N T : Residue p) : Residue p :=
  N*a*(180479495196000*T - 94615008087600) + N*(N*T*(94615008087600 - 180479495196000*T) +
    90239747598000*T)

lemma part10_ok (h : x∈Row.zeros p) (a N T : Residue p) :
    read x (part10 a N T) = Narrow.P10 (read x a) (read x N) (read x T) := by
  unfold part10 Narrow.P10
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

def part11 (a N T : Residue p) : Residue p :=
  N*a*(14617347544800*T + 25674824054880) + N*(N*T*(25674824054880 - 115447214282400*T) +
    7905300202800*T + 272459403216)

lemma part11_ok (h : x∈Row.zeros p) (a N T : Residue p) :
    read x (part11 a N T) = Narrow.P11 (read x a) (read x N) (read x T) := by
  unfold part11 Narrow.P11
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

end Classify

end ThreeBody.Space.RootSigns
