module

public import ThreeBody.SpaceNewtonEventSplit

/-! # A compact full-kernel test with two distinct close pairs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Flythrough
open Enclosures

def input : Problem :=
  ⟨3,4,5,1,(![-9/20,0,0],![0,23/40,0],![4/5,0,23/40]),(![100000,0,0],0,0)⟩

lemma valid : input.Valid := by decide +kernel

def panel (n : ℕ) : Panel :=
  let gap : ℚ := if n = 0 ∨ n = 8 ∨ n = 16 then 61/100 else 9/20
  ⟨200,1/10^6,gap, ((n:ℚ)+1)^2/10^6, ((n:ℚ)+1)/10,
    ((([-90+20*(n:ℤ),20],[],[])),([],[115],[]),([160],[],[115])),
    ([200],[200],[200])⟩

def path : List Panel := (List.range 17).map panel

def first : Report := ⟨.ab,448/10^8,452/10^8,565/1000,585/1000⟩

def second : Report := ⟨.ac,1248/10^8,1252/10^8,565/1000,585/1000⟩

def reports := [first,second]

def stops : Fin (reports.length+1) → ℚ := ![0,85/10^7,17/10^6]

def result := verify input (17/10^6) (9/20) (1/1000) 2 path

def accepts := result.isSome && count (origin input) path reports &&
  splits reports stops (17/10^6) path

end Newton.Flythrough

end ThreeBody.Space
