module

public import ThreeBody.WaveSevenCell000
public import ThreeBody.WaveSevenCell001
public import ThreeBody.WaveSevenCell002
public import ThreeBody.WaveSevenCell003
public import ThreeBody.WaveSevenCell004
public import ThreeBody.WaveSevenCell005
public import ThreeBody.WaveSevenCell006
public import ThreeBody.WaveSevenCell007
public import ThreeBody.WaveSevenCell008
public import ThreeBody.WaveSevenCell009
public import ThreeBody.WaveSevenCell010
public import ThreeBody.WaveSevenCell011
public import ThreeBody.WaveSevenCell012
public import ThreeBody.WaveSevenCell013
public import ThreeBody.WaveSevenCell014
public import ThreeBody.WaveSevenCell015
public import ThreeBody.WaveSevenCell016
public import ThreeBody.WaveSevenCell017
public import ThreeBody.WaveSevenCell018
public import ThreeBody.WaveSevenCell019
public import ThreeBody.WaveSevenCell020
public import ThreeBody.WaveSevenCell021
public import ThreeBody.WaveSevenCell022
public import ThreeBody.WaveSevenCell023
public import ThreeBody.WaveSevenCell024
public import ThreeBody.WaveSevenCell025
public import ThreeBody.WaveSevenCell026
public import ThreeBody.WaveSevenCell027
public import ThreeBody.WaveSevenCell028
public import ThreeBody.WaveSevenCell029
public import ThreeBody.WaveSevenCell030
public import ThreeBody.WaveSevenCell031
public import ThreeBody.WaveSevenCell032
public import ThreeBody.WaveSevenCell033
public import ThreeBody.WaveSevenCell034
public import ThreeBody.WaveSevenCell035
public import ThreeBody.WaveSevenCell036
public import ThreeBody.WaveSevenCell037
public import ThreeBody.WaveSevenCell038
public import ThreeBody.WaveSevenCell039
public import ThreeBody.WaveSevenCell040
public import ThreeBody.WaveSevenCell041
public import ThreeBody.WaveSevenCell042
public import ThreeBody.WaveSevenCell043
public import ThreeBody.WaveSevenCell044
public import ThreeBody.WaveSevenCell045
public import ThreeBody.WaveSevenCell046
public import ThreeBody.WaveSevenCell047
public import ThreeBody.WaveSevenCell048
public import ThreeBody.WaveSevenCell049
public import ThreeBody.WaveSevenCell050
public import ThreeBody.WaveSevenCell051
public import ThreeBody.WaveSevenCell052
public import ThreeBody.WaveSevenCell053
public import ThreeBody.WaveSevenCell054
public import ThreeBody.WaveSevenCell055
public import ThreeBody.WaveSevenCell056
public import ThreeBody.WaveSevenCell057
public import ThreeBody.WaveSevenCell058
public import ThreeBody.WaveSevenCell059
public import ThreeBody.WaveSevenCell060
public import ThreeBody.WaveSevenCell061
public import ThreeBody.WaveSevenCell062
public import ThreeBody.WaveSevenCell063
public import ThreeBody.WaveSevenCell064
public import ThreeBody.WaveSevenCell065
public import ThreeBody.WaveSevenCell066
public import ThreeBody.WaveSevenCell067
public import ThreeBody.WaveSevenCell068
public import ThreeBody.WaveSevenCell069
public import ThreeBody.WaveSevenCell070
public import ThreeBody.WaveSevenCell071
public import ThreeBody.WaveSevenCell072
public import ThreeBody.WaveSevenCell073
public import ThreeBody.WaveSevenCell074
public import ThreeBody.WaveSevenCell075
public import ThreeBody.WaveSevenCell076
public import ThreeBody.WaveSevenCell077
public import ThreeBody.WaveSevenCell078
public import ThreeBody.WaveSevenCell079
public import ThreeBody.WaveSevenCell080
public import ThreeBody.WaveSevenCell081
public import ThreeBody.WaveSevenCell082
public import ThreeBody.WaveSevenCell083
public import ThreeBody.WaveSevenCell084

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

def combined := (link (link (link (link (link (link part0 part1) (link part2 (link part3 part4))) (link (link part5 part6) (link part7 (link part8 part9)))) (link (link (link part10 part11) (link part12 (link part13 part14))) (link (link part15 (link part16 part17)) (link part18 (link part19 part20))))) (link (link (link (link part21 part22) (link part23 (link part24 part25))) (link (link part26 part27) (link part28 (link part29 part30)))) (link (link (link part31 part32) (link part33 (link part34 part35))) (link (link part36 (link part37 part38)) (link part39 (link part40 part41)))))) (link (link (link (link (link part42 part43) (link part44 (link part45 part46))) (link (link part47 part48) (link part49 (link part50 part51)))) (link (link (link part52 part53) (link part54 (link part55 part56))) (link (link part57 (link part58 part59)) (link part60 (link part61 part62))))) (link (link (link (link part63 part64) (link part65 (link part66 part67))) (link (link part68 (link part69 part70)) (link part71 (link part72 part73)))) (link (link (link part74 part75) (link part76 (link part77 part78))) (link (link part79 (link part80 part81)) (link part82 (link part83 part84)))))))

theorem all_cells : combined.Good conf rates :=
  (link_good (link_good (link_good (link_good (link_good (link_good cell0 cell1) (link_good cell2 (link_good cell3 cell4))) (link_good (link_good cell5 cell6) (link_good cell7 (link_good cell8 cell9)))) (link_good (link_good (link_good cell10 cell11) (link_good cell12 (link_good cell13 cell14))) (link_good (link_good cell15 (link_good cell16 cell17)) (link_good cell18 (link_good cell19 cell20))))) (link_good (link_good (link_good (link_good cell21 cell22) (link_good cell23 (link_good cell24 cell25))) (link_good (link_good cell26 cell27) (link_good cell28 (link_good cell29 cell30)))) (link_good (link_good (link_good cell31 cell32) (link_good cell33 (link_good cell34 cell35))) (link_good (link_good cell36 (link_good cell37 cell38)) (link_good cell39 (link_good cell40 cell41)))))) (link_good (link_good (link_good (link_good (link_good cell42 cell43) (link_good cell44 (link_good cell45 cell46))) (link_good (link_good cell47 cell48) (link_good cell49 (link_good cell50 cell51)))) (link_good (link_good (link_good cell52 cell53) (link_good cell54 (link_good cell55 cell56))) (link_good (link_good cell57 (link_good cell58 cell59)) (link_good cell60 (link_good cell61 cell62))))) (link_good (link_good (link_good (link_good cell63 cell64) (link_good cell65 (link_good cell66 cell67))) (link_good (link_good cell68 (link_good cell69 cell70)) (link_good cell71 (link_good cell72 cell73)))) (link_good (link_good (link_good cell74 cell75) (link_good cell76 (link_good cell77 cell78))) (link_good (link_good cell79 (link_good cell80 cell81)) (link_good cell82 (link_good cell83 cell84)))))))

def gravity : Ledger := [
  ⟨7,[
  (36,⟨[
  term 13 0 1 0 0 0 1 693 134217728,
  term 13 0 0 1 0 0 1 693 134217728,
  term 12 1 1 0 0 0 1 9009 134217728,
  term 12 1 0 1 0 0 1 9009 134217728,
  term 11 2 1 0 0 0 1 27027 67108864,
  term 11 2 0 1 0 0 1 27027 67108864,
  term 11 0 3 0 0 0 1 63 33554432,
  term 11 0 2 1 0 0 1 189 33554432,
  term 11 0 1 2 0 0 1 189 33554432,
  term 11 0 0 3 0 0 1 63 33554432,
  term 10 3 1 0 0 0 1 99099 67108864,
  term 10 3 0 1 0 0 1 99099 67108864,
  term 10 1 3 0 0 0 1 693 33554432,
  term 10 1 2 1 0 0 1 2079 33554432,
  term 10 1 1 2 0 0 1 2079 33554432,
  term 10 1 0 3 0 0 1 693 33554432,
  term 9 4 1 0 0 0 1 495495 134217728,
  term 9 4 0 1 0 0 1 495495 134217728,
  term 9 2 3 0 0 0 1 3465 33554432,
  term 9 2 2 1 0 0 1 10395 33554432,
  term 9 2 1 2 0 0 1 10395 33554432,
  term 9 2 0 3 0 0 1 3465 33554432,
  term 9 0 5 0 0 0 1 105 134217728,
  term 9 0 4 1 0 0 1 525 134217728,
  term 9 0 3 2 0 0 1 525 67108864,
  term 9 0 2 3 0 0 1 525 67108864,
  term 9 0 1 4 0 0 1 525 134217728,
  term 9 0 0 5 0 0 1 105 134217728,
  term 8 5 1 0 0 0 1 891891 134217728,
  term 8 5 0 1 0 0 1 891891 134217728]⟩),
  (35,⟨[
  term 8 3 3 0 0 0 1 10395 33554432,
  term 8 3 2 1 0 0 1 31185 33554432,
  term 8 3 1 2 0 0 1 31185 33554432,
  term 8 3 0 3 0 0 1 10395 33554432,
  term 8 1 5 0 0 0 1 945 134217728,
  term 8 1 4 1 0 0 1 4725 134217728,
  term 8 1 3 2 0 0 1 4725 67108864,
  term 8 1 2 3 0 0 1 4725 67108864,
  term 8 1 1 4 0 0 1 4725 134217728,
  term 8 1 0 5 0 0 1 945 134217728,
  term 7 6 1 0 0 0 1 297297 33554432,
  term 7 6 0 1 0 0 1 297297 33554432]⟩),
  (34,⟨[
  term 7 4 3 0 0 0 1 10395 16777216,
  term 7 4 2 1 0 0 1 31185 16777216,
  term 7 4 1 2 0 0 1 31185 16777216,
  term 7 4 0 3 0 0 1 10395 16777216,
  term 7 2 5 0 0 0 1 945 33554432,
  term 7 2 4 1 0 0 1 4725 33554432]⟩),
  (33,⟨[
  term 7 2 3 2 0 0 1 4725 16777216,
  term 7 2 2 3 0 0 1 4725 16777216,
  term 7 2 1 4 0 0 1 4725 33554432,
  term 7 2 0 5 0 0 1 945 33554432,
  term 6 7 1 0 0 0 1 297297 33554432,
  term 6 7 0 1 0 0 1 297297 33554432]⟩),
  (32,⟨[
  term 6 5 3 0 0 0 1 14553 16777216,
  term 6 5 2 1 0 0 1 43659 16777216,
  term 6 5 1 2 0 0 1 43659 16777216,
  term 6 5 0 3 0 0 1 14553 16777216,
  term 6 3 5 0 0 0 1 2205 33554432]⟩),
  (31,⟨[
  term 6 3 4 1 0 0 1 11025 33554432,
  term 6 3 3 2 0 0 1 11025 16777216,
  term 6 3 2 3 0 0 1 11025 16777216,
  term 6 3 1 4 0 0 1 11025 33554432,
  term 6 3 0 5 0 0 1 2205 33554432]⟩),
  (30,⟨[
  term 5 8 1 0 0 0 1 891891 134217728,
  term 5 8 0 1 0 0 1 891891 134217728]⟩),
  (29,⟨[
  term 5 6 3 0 0 0 1 14553 16777216,
  term 5 6 2 1 0 0 1 43659 16777216,
  term 5 6 1 2 0 0 1 43659 16777216,
  term 5 6 0 3 0 0 1 14553 16777216]⟩),
  (28,⟨[
  term 5 4 5 0 0 0 1 6615 67108864,
  term 5 4 4 1 0 0 1 33075 67108864,
  term 5 4 3 2 0 0 1 33075 33554432,
  term 5 4 2 3 0 0 1 33075 33554432,
  term 5 4 1 4 0 0 1 33075 67108864,
  term 5 4 0 5 0 0 1 6615 67108864]⟩),
  (26,⟨[
  term 5 0 9 0 0 0 1 (-105) 134217728,
  term 5 0 8 1 0 0 1 (-945) 134217728,
  term 5 0 7 2 0 0 1 (-945) 33554432,
  term 5 0 6 3 0 0 1 (-2205) 33554432,
  term 5 0 5 4 0 0 1 (-6615) 67108864,
  term 5 0 4 5 0 0 1 (-6615) 67108864,
  term 5 0 3 6 0 0 1 (-2205) 33554432,
  term 5 0 2 7 0 0 1 (-945) 33554432,
  term 5 0 1 8 0 0 1 (-945) 134217728,
  term 5 0 0 9 0 0 1 (-105) 134217728,
  term 4 9 1 0 0 0 1 495495 134217728,
  term 4 9 0 1 0 0 1 495495 134217728,
  term 4 7 3 0 0 0 1 10395 16777216]⟩),
  (25,⟨[
  term 4 7 2 1 0 0 1 31185 16777216,
  term 4 7 1 2 0 0 1 31185 16777216,
  term 4 7 0 3 0 0 1 10395 16777216,
  term 4 5 5 0 0 0 1 6615 67108864,
  term 4 5 4 1 0 0 1 33075 67108864]⟩),
  (24,⟨[
  term 4 5 3 2 0 0 1 33075 33554432,
  term 4 5 2 3 0 0 1 33075 33554432,
  term 4 5 1 4 0 0 1 33075 67108864,
  term 4 5 0 5 0 0 1 6615 67108864]⟩),
  (22,⟨[
  term 4 1 9 0 0 0 1 (-525) 134217728,
  term 4 1 8 1 0 0 1 (-4725) 134217728,
  term 4 1 7 2 0 0 1 (-4725) 33554432,
  term 4 1 6 3 0 0 1 (-11025) 33554432,
  term 4 1 5 4 0 0 1 (-33075) 67108864,
  term 4 1 4 5 0 0 1 (-33075) 67108864,
  term 4 1 3 6 0 0 1 (-11025) 33554432]⟩),
  (21,⟨[
  term 4 1 2 7 0 0 1 (-4725) 33554432,
  term 4 1 1 8 0 0 1 (-4725) 134217728,
  term 4 1 0 9 0 0 1 (-525) 134217728,
  term 3 10 1 0 0 0 1 99099 67108864,
  term 3 10 0 1 0 0 1 99099 67108864,
  term 3 8 3 0 0 0 1 10395 33554432,
  term 3 8 2 1 0 0 1 31185 33554432,
  term 3 8 1 2 0 0 1 31185 33554432,
  term 3 8 0 3 0 0 1 10395 33554432]⟩),
  (20,⟨[
  term 3 6 5 0 0 0 1 2205 33554432,
  term 3 6 4 1 0 0 1 11025 33554432,
  term 3 6 3 2 0 0 1 11025 16777216,
  term 3 6 2 3 0 0 1 11025 16777216,
  term 3 6 1 4 0 0 1 11025 33554432,
  term 3 6 0 5 0 0 1 2205 33554432]⟩),
  (18,⟨[
  term 3 2 9 0 0 0 1 (-525) 67108864,
  term 3 2 8 1 0 0 1 (-4725) 67108864,
  term 3 2 7 2 0 0 1 (-4725) 16777216,
  term 3 2 6 3 0 0 1 (-11025) 16777216]⟩),
  (17,⟨[
  term 3 2 5 4 0 0 1 (-33075) 33554432,
  term 3 2 4 5 0 0 1 (-33075) 33554432,
  term 3 2 3 6 0 0 1 (-11025) 16777216,
  term 3 2 2 7 0 0 1 (-4725) 16777216,
  term 3 2 1 8 0 0 1 (-4725) 67108864,
  term 3 2 0 9 0 0 1 (-525) 67108864,
  term 3 0 11 0 0 0 1 (-63) 33554432,
  term 3 0 10 1 0 0 1 (-693) 33554432,
  term 3 0 9 2 0 0 1 (-3465) 33554432,
  term 3 0 8 3 0 0 1 (-10395) 33554432,
  term 3 0 7 4 0 0 1 (-10395) 16777216]⟩),
  (16,⟨[
  term 3 0 6 5 0 0 1 (-14553) 16777216,
  term 3 0 5 6 0 0 1 (-14553) 16777216,
  term 3 0 4 7 0 0 1 (-10395) 16777216,
  term 3 0 3 8 0 0 1 (-10395) 33554432,
  term 3 0 2 9 0 0 1 (-3465) 33554432,
  term 3 0 1 10 0 0 1 (-693) 33554432,
  term 3 0 0 11 0 0 1 (-63) 33554432,
  term 2 11 1 0 0 0 1 27027 67108864,
  term 2 11 0 1 0 0 1 27027 67108864,
  term 2 9 3 0 0 0 1 3465 33554432,
  term 2 9 2 1 0 0 1 10395 33554432,
  term 2 9 1 2 0 0 1 10395 33554432,
  term 2 9 0 3 0 0 1 3465 33554432,
  term 2 7 5 0 0 0 1 945 33554432,
  term 2 7 4 1 0 0 1 4725 33554432,
  term 2 7 3 2 0 0 1 4725 16777216,
  term 2 7 2 3 0 0 1 4725 16777216,
  term 2 7 1 4 0 0 1 4725 33554432,
  term 2 7 0 5 0 0 1 945 33554432]⟩),
  (14,⟨[
  term 2 3 9 0 0 0 1 (-525) 67108864,
  term 2 3 8 1 0 0 1 (-4725) 67108864,
  term 2 3 7 2 0 0 1 (-4725) 16777216,
  term 2 3 6 3 0 0 1 (-11025) 16777216,
  term 2 3 5 4 0 0 1 (-33075) 33554432,
  term 2 3 4 5 0 0 1 (-33075) 33554432]⟩),
  (13,⟨[
  term 2 3 3 6 0 0 1 (-11025) 16777216,
  term 2 3 2 7 0 0 1 (-4725) 16777216,
  term 2 3 1 8 0 0 1 (-4725) 67108864,
  term 2 3 0 9 0 0 1 (-525) 67108864,
  term 2 1 11 0 0 0 1 (-189) 33554432,
  term 2 1 10 1 0 0 1 (-2079) 33554432,
  term 2 1 9 2 0 0 1 (-10395) 33554432,
  term 2 1 8 3 0 0 1 (-31185) 33554432,
  term 2 1 7 4 0 0 1 (-31185) 16777216,
  term 2 1 6 5 0 0 1 (-43659) 16777216]⟩),
  (12,⟨[
  term 2 1 5 6 0 0 1 (-43659) 16777216,
  term 2 1 4 7 0 0 1 (-31185) 16777216,
  term 2 1 3 8 0 0 1 (-31185) 33554432,
  term 2 1 2 9 0 0 1 (-10395) 33554432,
  term 2 1 1 10 0 0 1 (-2079) 33554432,
  term 2 1 0 11 0 0 1 (-189) 33554432,
  term 1 12 1 0 0 0 1 9009 134217728,
  term 1 12 0 1 0 0 1 9009 134217728,
  term 1 10 3 0 0 0 1 693 33554432,
  term 1 10 2 1 0 0 1 2079 33554432,
  term 1 10 1 2 0 0 1 2079 33554432,
  term 1 10 0 3 0 0 1 693 33554432,
  term 1 8 5 0 0 0 1 945 134217728,
  term 1 8 4 1 0 0 1 4725 134217728,
  term 1 8 3 2 0 0 1 4725 67108864,
  term 1 8 2 3 0 0 1 4725 67108864,
  term 1 8 1 4 0 0 1 4725 134217728,
  term 1 8 0 5 0 0 1 945 134217728]⟩),
  (11,⟨[
  term 1 4 9 0 0 0 1 (-525) 134217728,
  term 1 4 8 1 0 0 1 (-4725) 134217728,
  term 1 4 7 2 0 0 1 (-4725) 33554432,
  term 1 4 6 3 0 0 1 (-11025) 33554432,
  term 1 4 5 4 0 0 1 (-33075) 67108864,
  term 1 4 4 5 0 0 1 (-33075) 67108864]⟩),
  (10,⟨[
  term 1 4 3 6 0 0 1 (-11025) 33554432,
  term 1 4 2 7 0 0 1 (-4725) 33554432,
  term 1 4 1 8 0 0 1 (-4725) 134217728,
  term 1 4 0 9 0 0 1 (-525) 134217728,
  term 1 2 11 0 0 0 1 (-189) 33554432,
  term 1 2 10 1 0 0 1 (-2079) 33554432,
  term 1 2 9 2 0 0 1 (-10395) 33554432,
  term 1 2 8 3 0 0 1 (-31185) 33554432,
  term 1 2 7 4 0 0 1 (-31185) 16777216,
  term 1 2 6 5 0 0 1 (-43659) 16777216,
  term 1 2 5 6 0 0 1 (-43659) 16777216,
  term 1 2 4 7 0 0 1 (-31185) 16777216,
  term 1 2 3 8 0 0 1 (-31185) 33554432,
  term 1 2 2 9 0 0 1 (-10395) 33554432]⟩),
  (9,⟨[
  term 1 2 1 10 0 0 1 (-2079) 33554432,
  term 1 2 0 11 0 0 1 (-189) 33554432,
  term 1 0 13 0 0 0 1 (-693) 134217728,
  term 1 0 12 1 0 0 1 (-9009) 134217728,
  term 1 0 11 2 0 0 1 (-27027) 67108864,
  term 1 0 10 3 0 0 1 (-99099) 67108864,
  term 1 0 9 4 0 0 1 (-495495) 134217728,
  term 1 0 8 5 0 0 1 (-891891) 134217728,
  term 1 0 7 6 0 0 1 (-297297) 33554432,
  term 1 0 6 7 0 0 1 (-297297) 33554432,
  term 1 0 5 8 0 0 1 (-891891) 134217728,
  term 1 0 4 9 0 0 1 (-495495) 134217728,
  term 1 0 3 10 0 0 1 (-99099) 67108864,
  term 1 0 2 11 0 0 1 (-27027) 67108864,
  term 1 0 1 12 0 0 1 (-9009) 134217728,
  term 1 0 0 13 0 0 1 (-693) 134217728,
  term 0 13 1 0 0 0 1 693 134217728,
  term 0 13 0 1 0 0 1 693 134217728,
  term 0 11 3 0 0 0 1 63 33554432,
  term 0 11 2 1 0 0 1 189 33554432,
  term 0 11 1 2 0 0 1 189 33554432,
  term 0 11 0 3 0 0 1 63 33554432,
  term 0 9 5 0 0 0 1 105 134217728,
  term 0 9 4 1 0 0 1 525 134217728,
  term 0 9 3 2 0 0 1 525 67108864,
  term 0 9 2 3 0 0 1 525 67108864,
  term 0 9 1 4 0 0 1 525 134217728,
  term 0 9 0 5 0 0 1 105 134217728,
  term 0 5 9 0 0 0 1 (-105) 134217728,
  term 0 5 8 1 0 0 1 (-945) 134217728,
  term 0 5 7 2 0 0 1 (-945) 33554432,
  term 0 5 6 3 0 0 1 (-2205) 33554432,
  term 0 5 5 4 0 0 1 (-6615) 67108864,
  term 0 5 4 5 0 0 1 (-6615) 67108864,
  term 0 5 3 6 0 0 1 (-2205) 33554432]⟩),
  (8,⟨[
  term 0 5 2 7 0 0 1 (-945) 33554432,
  term 0 5 1 8 0 0 1 (-945) 134217728,
  term 0 5 0 9 0 0 1 (-105) 134217728,
  term 0 3 11 0 0 0 1 (-63) 33554432,
  term 0 3 10 1 0 0 1 (-693) 33554432,
  term 0 3 9 2 0 0 1 (-3465) 33554432,
  term 0 3 8 3 0 0 1 (-10395) 33554432,
  term 0 3 7 4 0 0 1 (-10395) 16777216,
  term 0 3 6 5 0 0 1 (-14553) 16777216,
  term 0 3 5 6 0 0 1 (-14553) 16777216,
  term 0 3 4 7 0 0 1 (-10395) 16777216,
  term 0 3 3 8 0 0 1 (-10395) 33554432,
  term 0 3 2 9 0 0 1 (-3465) 33554432,
  term 0 3 1 10 0 0 1 (-693) 33554432,
  term 0 3 0 11 0 0 1 (-63) 33554432,
  term 0 1 13 0 0 0 1 (-693) 134217728,
  term 0 1 12 1 0 0 1 (-9009) 134217728,
  term 0 1 11 2 0 0 1 (-27027) 67108864,
  term 0 1 10 3 0 0 1 (-99099) 67108864,
  term 0 1 9 4 0 0 1 (-495495) 134217728,
  term 0 1 8 5 0 0 1 (-891891) 134217728,
  term 0 1 7 6 0 0 1 (-297297) 33554432,
  term 0 1 6 7 0 0 1 (-297297) 33554432,
  term 0 1 5 8 0 0 1 (-891891) 134217728,
  term 0 1 4 9 0 0 1 (-495495) 134217728,
  term 0 1 3 10 0 0 1 (-99099) 67108864,
  term 0 1 2 11 0 0 1 (-27027) 67108864,
  term 0 1 1 12 0 0 1 (-9009) 134217728,
  term 0 1 0 13 0 0 1 (-693) 134217728]⟩)]⟩,
  ⟨5,[
  (1,⟨[
  term 9 0 1 0 0 0 1 35 131072,
  term 9 0 0 1 0 0 1 35 131072,
  term 8 1 1 0 0 0 1 315 131072,
  term 8 1 0 1 0 0 1 315 131072,
  term 7 2 1 0 0 0 1 315 32768,
  term 7 2 0 1 0 0 1 315 32768,
  term 7 0 3 0 0 0 1 5 65536,
  term 7 0 2 1 0 0 1 15 65536,
  term 7 0 1 2 0 0 1 15 65536,
  term 7 0 0 3 0 0 1 5 65536,
  term 6 3 1 0 0 0 1 735 32768,
  term 6 3 0 1 0 0 1 735 32768,
  term 6 1 3 0 0 0 1 35 65536,
  term 6 1 2 1 0 0 1 105 65536,
  term 6 1 1 2 0 0 1 105 65536,
  term 6 1 0 3 0 0 1 35 65536,
  term 5 4 1 0 0 0 1 2205 65536,
  term 5 4 0 1 0 0 1 2205 65536,
  term 5 2 3 0 0 0 1 105 65536,
  term 5 2 2 1 0 0 1 315 65536,
  term 5 2 1 2 0 0 1 315 65536,
  term 5 2 0 3 0 0 1 105 65536,
  term 4 5 1 0 0 0 1 2205 65536,
  term 4 5 0 1 0 0 1 2205 65536,
  term 4 3 3 0 0 0 1 175 65536,
  term 4 3 2 1 0 0 1 525 65536,
  term 4 3 1 2 0 0 1 525 65536,
  term 4 3 0 3 0 0 1 175 65536,
  term 3 6 1 0 0 0 1 735 32768,
  term 3 6 0 1 0 0 1 735 32768,
  term 3 4 3 0 0 0 1 175 65536,
  term 3 4 2 1 0 0 1 525 65536,
  term 3 4 1 2 0 0 1 525 65536,
  term 3 4 0 3 0 0 1 175 65536]⟩),
  (0,⟨[
  term 3 0 7 0 0 0 1 (-5) 65536,
  term 3 0 6 1 0 0 1 (-35) 65536,
  term 3 0 5 2 0 0 1 (-105) 65536,
  term 3 0 4 3 0 0 1 (-175) 65536,
  term 3 0 3 4 0 0 1 (-175) 65536,
  term 3 0 2 5 0 0 1 (-105) 65536,
  term 3 0 1 6 0 0 1 (-35) 65536,
  term 3 0 0 7 0 0 1 (-5) 65536,
  term 2 7 1 0 0 0 1 315 32768,
  term 2 7 0 1 0 0 1 315 32768,
  term 2 5 3 0 0 0 1 105 65536,
  term 2 5 2 1 0 0 1 315 65536,
  term 2 5 1 2 0 0 1 315 65536,
  term 2 5 0 3 0 0 1 105 65536,
  term 2 1 7 0 0 0 1 (-15) 65536,
  term 2 1 6 1 0 0 1 (-105) 65536,
  term 2 1 5 2 0 0 1 (-315) 65536,
  term 2 1 4 3 0 0 1 (-525) 65536,
  term 2 1 3 4 0 0 1 (-525) 65536,
  term 2 1 2 5 0 0 1 (-315) 65536,
  term 2 1 1 6 0 0 1 (-105) 65536,
  term 2 1 0 7 0 0 1 (-15) 65536,
  term 1 8 1 0 0 0 1 315 131072,
  term 1 8 0 1 0 0 1 315 131072,
  term 1 6 3 0 0 0 1 35 65536,
  term 1 6 2 1 0 0 1 105 65536,
  term 1 6 1 2 0 0 1 105 65536,
  term 1 6 0 3 0 0 1 35 65536,
  term 1 2 7 0 0 0 1 (-15) 65536,
  term 1 2 6 1 0 0 1 (-105) 65536,
  term 1 2 5 2 0 0 1 (-315) 65536,
  term 1 2 4 3 0 0 1 (-525) 65536,
  term 1 2 3 4 0 0 1 (-525) 65536,
  term 1 2 2 5 0 0 1 (-315) 65536,
  term 1 2 1 6 0 0 1 (-105) 65536,
  term 1 2 0 7 0 0 1 (-15) 65536,
  term 1 0 9 0 0 0 1 (-35) 131072,
  term 1 0 8 1 0 0 1 (-315) 131072,
  term 1 0 7 2 0 0 1 (-315) 32768,
  term 1 0 6 3 0 0 1 (-735) 32768,
  term 1 0 5 4 0 0 1 (-2205) 65536,
  term 1 0 4 5 0 0 1 (-2205) 65536,
  term 1 0 3 6 0 0 1 (-735) 32768,
  term 1 0 2 7 0 0 1 (-315) 32768,
  term 1 0 1 8 0 0 1 (-315) 131072,
  term 1 0 0 9 0 0 1 (-35) 131072,
  term 0 9 1 0 0 0 1 35 131072,
  term 0 9 0 1 0 0 1 35 131072,
  term 0 7 3 0 0 0 1 5 65536,
  term 0 7 2 1 0 0 1 15 65536,
  term 0 7 1 2 0 0 1 15 65536,
  term 0 7 0 3 0 0 1 5 65536,
  term 0 3 7 0 0 0 1 (-5) 65536,
  term 0 3 6 1 0 0 1 (-35) 65536,
  term 0 3 5 2 0 0 1 (-105) 65536,
  term 0 3 4 3 0 0 1 (-175) 65536,
  term 0 3 3 4 0 0 1 (-175) 65536,
  term 0 3 2 5 0 0 1 (-105) 65536,
  term 0 3 1 6 0 0 1 (-35) 65536,
  term 0 3 0 7 0 0 1 (-5) 65536,
  term 0 1 9 0 0 0 1 (-35) 131072,
  term 0 1 8 1 0 0 1 (-315) 131072,
  term 0 1 7 2 0 0 1 (-315) 32768,
  term 0 1 6 3 0 0 1 (-735) 32768,
  term 0 1 5 4 0 0 1 (-2205) 65536,
  term 0 1 4 5 0 0 1 (-2205) 65536,
  term 0 1 3 6 0 0 1 (-735) 32768,
  term 0 1 2 7 0 0 1 (-315) 32768,
  term 0 1 1 8 0 0 1 (-315) 131072,
  term 0 1 0 9 0 0 1 (-35) 131072]⟩)]⟩,
  ⟨3,[
  (0,⟨[
  term 5 0 1 0 0 0 1 3 256,
  term 5 0 0 1 0 0 1 3 256,
  term 4 1 1 0 0 0 1 15 256,
  term 4 1 0 1 0 0 1 15 256,
  term 3 2 1 0 0 0 1 15 128,
  term 3 2 0 1 0 0 1 15 128,
  term 2 3 1 0 0 0 1 15 128,
  term 2 3 0 1 0 0 1 15 128,
  term 1 4 1 0 0 0 1 15 256,
  term 1 4 0 1 0 0 1 15 256,
  term 1 0 5 0 0 0 1 (-3) 256,
  term 1 0 4 1 0 0 1 (-15) 256,
  term 1 0 3 2 0 0 1 (-15) 128,
  term 1 0 2 3 0 0 1 (-15) 128,
  term 1 0 1 4 0 0 1 (-15) 256,
  term 1 0 0 5 0 0 1 (-3) 256,
  term 0 5 1 0 0 0 1 3 256,
  term 0 5 0 1 0 0 1 3 256,
  term 0 1 5 0 0 0 1 (-3) 256,
  term 0 1 4 1 0 0 1 (-15) 256,
  term 0 1 3 2 0 0 1 (-15) 128,
  term 0 1 2 3 0 0 1 (-15) 128,
  term 0 1 1 4 0 0 1 (-15) 256,
  term 0 1 0 5 0 0 1 (-3) 256]⟩)]⟩]
def entries := gravity ++ combined.book

theorem good_force : equal rates.force ⟨body gravity,rates.force.error⟩ = true := by
  decide +kernel

theorem cost_sign : 0 ≤ rates.force.error + combined.cost := by decide +kernel

theorem price : tailCost conf (rates.force.error+combined.cost) ≤ 19/10^17 := by
  decide +kernel

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
