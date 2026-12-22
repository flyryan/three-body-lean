module

public import ThreeBody.WaveSevenField
public import ThreeBody.SpaceFlyoutReduceBinder
meta import Ledger.Witness

@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

def linput30 : Jet := inputRow% 30
def lview30 : Jet := launchRow% 30
def part30 : Parcel :=
  ⟨linput30.series,lview30.series,ledgerRow% 30,errorRow% 30⟩

theorem cell30 : (part30).Good conf rates := by
  apply Parcel.check <;> decide +kernel

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
