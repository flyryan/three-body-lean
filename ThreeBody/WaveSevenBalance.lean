module

public import ThreeBody.WaveSevenCut000
public import ThreeBody.WaveSevenCut001
public import ThreeBody.WaveSevenCut002
public import ThreeBody.WaveSevenCut003
public import ThreeBody.WaveSevenCut004
public import ThreeBody.WaveSevenCut005
public import ThreeBody.WaveSevenCut006
public import ThreeBody.WaveSevenCut007
public import ThreeBody.WaveSevenCut008
public import ThreeBody.WaveSevenCut009
public import ThreeBody.WaveSevenCut010
public import ThreeBody.WaveSevenCut011
public import ThreeBody.WaveSevenCut012
public import ThreeBody.WaveSevenCut013
public import ThreeBody.WaveSevenCut014
public import ThreeBody.WaveSevenCut015
public import ThreeBody.WaveSevenCut016
public import ThreeBody.WaveSevenCut017
public import ThreeBody.WaveSevenCut018
public import ThreeBody.WaveSevenCut019
public import ThreeBody.WaveSevenCut020
public import ThreeBody.WaveSevenCut021
public import ThreeBody.WaveSevenCut022
public import ThreeBody.WaveSevenCut023
public import ThreeBody.WaveSevenCut024
public import ThreeBody.WaveSevenCut025
public import ThreeBody.WaveSevenCut026
public import ThreeBody.WaveSevenCut027
public import ThreeBody.WaveSevenCut028
public import ThreeBody.WaveSevenCut029
public import ThreeBody.WaveSevenCut030
public import ThreeBody.WaveSevenCut031
public import ThreeBody.WaveSevenCut032
public import ThreeBody.WaveSevenCut033
public import ThreeBody.WaveSevenCut034
public import ThreeBody.WaveSevenCut035
public import ThreeBody.WaveSevenCut036

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

theorem no_more : exhausted entries 37 = true := by decide +kernel

theorem zero : Clean entries 0 :=
  lower check0 (
    lower check1 (
    lower check2 (
    lower check3 (
    lower check4 (
    lower check5 (
    lower check6 (
    lower check7 (
    lower check8 (
    lower check9 (
    lower check10 (
    lower check11 (
    lower check12 (
    lower check13 (
    lower check14 (
    lower check15 (
    lower check16 (
    lower check17 (
    lower check18 (
    lower check19 (
    lower check20 (
    lower check21 (
    lower check22 (
    lower check23 (
    lower check24 (
    lower check25 (
    lower check26 (
    lower check27 (
    lower check28 (
    lower check29 (
    lower check30 (
    lower check31 (
    lower check32 (
    lower check33 (
    lower check34 (
    lower check35 (
    lower check36 (
    cleared no_more)))))))))))))))))))))))))))))))))))))

def loose : Numerical.Formula := ⟨combined.dense,19/10^17⟩

theorem loose_bound : Priced conf loose :=
  from_books dynamics all_cells good_force zero degree cost_sign price

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
