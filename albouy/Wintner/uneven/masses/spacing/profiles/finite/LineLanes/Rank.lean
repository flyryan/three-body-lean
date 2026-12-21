module

public import LineLanes.Witness0
public import LineLanes.Witness1
public import LineLanes.Witness2
public import LineLanes.Witness3
public import LineLanes.Witness4
public import LineLanes.Witness5
public import LineLanes.Witness6
public import LineLanes.Witness7
public import LineLanes.Witness8
public import LineLanes.Witness9
public import LineLanes.Witness10
public import LineLanes.Witness11

@[expose] public section
namespace LineLanes.Data

set_option maxRecDepth 6000
set_option maxHeartbeats 24000000

def keys := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11

theorem complete : clean rows (width rows) keys :=
  (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join (clean.join part0OK part1OK) part2OK) part3OK) part4OK) part5OK) part6OK) part7OK) part8OK) part9OK) part10OK) part11OK)

theorem vanishes {K : Type} [Field K] [CharZero K] {x : ℕ → K} (sol : solves x bundles) (fin : ∀ j, j ∉ keys → x j=0) (j : ℕ) :
    x j = 0 := transfer valid matches_table short complete sol fin j

end LineLanes.Data
