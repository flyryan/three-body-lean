module

public import ThreeBody.SpaceSturmBase

/-! # Residue evaluations of the first five polynomials -/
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

def part3 (a N T D : Residue p) : Residue p :=
  D*(-1464120*T - 44982) + N*(D*T*(2969400*T - 1095444) + N*(D*T^2*(1834560*T - 3100230) +
    T*(T*(T*(11589480 - 8965530*T) - 379750) - 257055)) + T*(T*(4953900*T - 6181056) + 227850) +
    113460) + T*(772632 - 233730*T) + a*(D*(28224000*T - 1095444) + N*(D*T*(27756540 - 78233400*T)
    + T*(T*(6923700*T + 23178960) - 1139250) - 257055) + T*(-4454100*T - 6181056) +
    a*(D*(-23020200*T - 3100230) + T*(11589480 - 12634650*T)))

lemma part3_ok (h : x∈Row.zeros p) (a N T D : Residue p) :
    read x (part3 a N T D) = Narrow.P3 (read x a) (read x N) (read x T) (read x D) := by
  unfold part3 Narrow.P3
  simp only [read_mul h,read_pow h,read_sub,read_add,read_neg]
  repeat rw [read_many]

def part4 (a N T : Residue p) : Residue p :=
  N*T*(15876 - 25900*T) + 1680*T + a*(15876 - 77700*T) - 276

lemma part4_ok (h : x∈Row.zeros p) (a N T : Residue p) :
    read x (part4 a N T) = Narrow.P4 (read x a) (read x N) (read x T) := by
  unfold part4 Narrow.P4
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

def part5 (a N T : Residue p) : Residue p :=
  N*T*(23100*T - 10032) - 4620*T + a*(10032 - 23100*T)

lemma part5_ok (h : x∈Row.zeros p) (a N T : Residue p) :
    read x (part5 a N T) = Narrow.P5 (read x a) (read x N) (read x T) := by
  unfold part5 Narrow.P5
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

def part6 (a N T D : Residue p) : Residue p :=
  5670*D + N*(6615*D*T - 2250*T) + a*(6615*D - 750) - 2250

lemma part6_ok (h : x∈Row.zeros p) (a N T D : Residue p) :
    read x (part6 a N T D) = Narrow.P6 (read x a) (read x N) (read x T) (read x D) := by
  unfold part6 Narrow.P6
  simp only [read_mul h,read_sub,read_add]
  repeat rw [read_many]

def part7 (a N T D : Residue p) : Residue p :=
  N*(-13230*D*T + 4500*T) + a*(13230*D - 4500) + 900

lemma part7_ok (h : x∈Row.zeros p) (a N T D : Residue p) :
    read x (part7 a N T D) = Narrow.P7 (read x a) (read x N) (read x T) (read x D) := by
  unfold part7 Narrow.P7
  simp only [read_mul h,read_sub,read_add,read_neg]
  repeat rw [read_many]

end Classify

end ThreeBody.Space.RootSigns
