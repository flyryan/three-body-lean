module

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
public import ThreeBody.SpaceFlyoutReduceDigest

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

def lView31T41 : Jet := tile 0 1 [
  entry 5 [
  term 11 3 0 0 0 0 0 984375 4096,
  term 10 4 0 0 0 0 0 984375 8192,
  term 10 0 0 0 2 0 0 7875 32768,
  term 10 0 0 0 0 0 0 124775 1048576,
  term 9 5 0 0 0 0 0 984375 2048,
  term 9 3 0 0 2 0 0 (-196875) 4096,
  term 9 3 0 0 0 1 0 65625 512,
  term 9 3 0 0 0 0 0 (-590625) 4096,
  term 9 3 0 0 (-1) 0 0 (-84375) 128,
  term 9 1 0 0 2 0 0 4375 384,
  term 9 1 0 0 0 0 0 63805 16384,
  term 9 1 0 0 (-1) 0 0 (-12825) 2048,
  term 8 6 0 0 0 0 0 984375 8192,
  term 8 4 0 0 2 0 0 (-196875) 8192,
  term 8 4 0 0 0 1 0 65625 1024,
  term 8 4 0 0 0 0 0 (-590625) 8192,
  term 8 4 0 0 (-1) 0 0 (-84375) 256,
  term 8 2 0 0 2 0 0 1295875 131072,
  term 8 2 0 0 0 0 0 (-4241475) 1048576,
  term 8 2 0 0 (-1) 0 0 (-5625) 2048,
  term 8 0 0 0 0 1 0 525 4096,
  term 7 5 0 0 2 0 0 (-721875) 16384,
  term 7 5 0 0 0 1 0 196875 512,
  term 7 5 0 0 0 0 0 (-66850875) 262144,
  term 7 5 0 0 (-1) 0 0 (-253125) 128,
  term 7 3 0 0 2 0 0 1709225 49152,
  term 7 3 0 0 0 1 0 (-39375) 512,
  term 7 3 0 0 0 0 0 (-472325) 32768,
  term 7 3 0 0 (-1) 0 0 57825 256,
  term 7 1 0 0 0 1 0 35525 12288,
  term 6 8 0 0 0 0 0 (-2953125) 32768,
  term 6 6 0 0 2 0 0 590625 16384,
  term 6 6 0 0 0 1 0 196875 2048,
  term 6 6 0 0 (-1) 0 0 (-253125) 512,
  term 6 4 0 0 2 0 0 (-196875) 131072,
  term 6 4 0 0 0 1 0 (-118125) 4096,
  term 6 4 0 0 0 0 0 (-4062275) 524288,
  term 6 4 0 0 (-1) 0 0 174375 2048,
  term 6 2 0 0 0 1 0 8925 8192,
  term 5 11 0 0 (-2) 0 0 4921875 65536,
  term 5 9 0 0 2 0 0 (-984375) 8192,
  term 5 9 0 0 0 0 0 (-2953125) 8192,
  term 5 9 0 0 (-2) 1 0 (-328125) 2048,
  term 5 9 0 0 (-3) 0 0 1265625 1024,
  term 5 7 0 0 2 0 0 6234375 32768,
  term 5 7 0 0 0 1 0 2428125 8192,
  term 5 7 0 0 0 0 0 22903125 262144,
  term 5 7 0 0 (-1) 0 0 (-5990625) 4096,
  term 5 7 0 0 (-2) 2 0 65625 1024,
  term 5 7 0 0 (-2) 1 0 65625 8192,
  term 5 7 0 0 (-2) 0 0 590625 65536,
  term 5 7 0 0 (-3) 1 0 (-253125) 256,
  term 5 7 0 0 (-3) 0 0 (-253125) 1024,
  term 5 7 0 0 (-4) 0 0 (-1771875) 4096,
  term 5 5 0 0 2 0 0 (-53375) 1536,
  term 5 5 0 0 0 1 0 (-118125) 1024,
  term 5 5 0 0 0 0 0 63875 8192,
  term 5 5 0 0 (-1) 0 0 720225 2048,
  term 5 5 0 0 (-2) 2 0 (-4375) 1024,
  term 5 5 0 0 (-3) 1 0 16875 64,
  term 5 5 0 0 (-4) 0 0 118125 1024,
  term 5 3 0 0 0 1 0 30275 3072,
  term 5 3 0 0 (-2) 2 0 (-2625) 1024,
  term 4 10 0 0 0 0 0 (-2953125) 32768,
  term 4 8 0 0 2 0 0 590625 16384,
  term 4 8 0 0 0 1 0 196875 4096,
  term 4 8 0 0 0 0 0 1771875 32768,
  term 4 8 0 0 (-1) 0 0 (-253125) 1024,
  term 4 6 0 0 2 0 0 (-669375) 32768,
  term 4 6 0 0 0 1 0 (-118125) 4096,
  term 4 6 0 0 0 0 0 752675 65536,
  term 4 6 0 0 (-1) 0 0 343125 4096,
  term 4 4 0 0 0 1 0 39375 8192,
  term 3 11 0 0 0 0 0 (-984375) 8192,
  term 3 9 0 0 2 0 0 196875 8192,
  term 3 9 0 0 0 1 0 65625 1024,
  term 3 9 0 0 0 0 0 590625 8192,
  term 3 9 0 0 (-1) 0 0 (-84375) 256,
  term 3 7 0 0 2 0 0 (-1968575) 98304,
  term 3 7 0 0 0 1 0 (-39375) 1024,
  term 3 7 0 0 0 0 0 3141425 131072,
  term 3 7 0 0 (-1) 0 0 7425 64,
  term 3 5 0 0 0 1 0 175 24,
  term 2 8 0 0 2 0 0 (-11375) 131072,
  term 2 8 0 0 0 0 0 7454475 1048576,
  term 2 6 0 0 0 1 0 175 8192,
  term 1 9 0 0 0 0 0 276675 262144,
  term 1 9 0 0 (-1) 0 0 (-1575) 2048]]

theorem proofView31T41 : View ((link (link (link part31 part32) (link part33 (link part34 part35))) (link (link part36 (link part37 part38)) (link part39 (link part40 part41))))).dense lView31T41.series :=
  (View.self ((link (link (link part31 part32) (link part33 (link part34 part35))) (link (link part36 (link part37 part38)) (link part39 (link part40 part41))))).dense).shrink (by decide +kernel)

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
