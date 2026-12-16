module

public import ThreeBody.SpaceRarityOptPoly

/-! # Checking the first and second variation bounds in one box -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Rarity.Hull

def offsets : Hull := ⟨264586478108016,0,16888498602640⟩
def normals : Hull := ⟨81627743246090,0,19703248369747⟩
def timeset : Hull := ⟨197032483697,0,112589990685⟩
def directions : Hull := ⟨83035118129643,0,1688849860265⟩

def eval (e : Expr) := Jet.ball offsets normals timeset directions e
def unitF : Hull := 2268*2268
def unitG : Hull := 11616*7082460*unitF

def passesF (b : Jet Hull) :=
  (b.dr+9*unitF).below &&
  (b.xx+400000*unitF).below &&
  (b.xy+11000*unitF).above &&
  (b.xy-11000*unitF).below &&
  (b.yy+220*unitF).below

def passesG (b : Jet Hull) :=
  b.dr.above && (500*b.dr-unitG).below &&
  (2*b.xx+unitG).below &&
  (2*b.xy+unitG).above &&
  (2*b.xy-unitG).below &&
  (5*b.yy+unitG).below

set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

lemma eqn_bounds : passesF (eval eqn)=true := by decide +kernel

lemma env_bounds : passesG (eval env)=true := by decide +kernel

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
