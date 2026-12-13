module

public import ThreeBody.SpatialLongAccept
public import ThreeBody.SpatialNominalInputs

/-! # Thirteen proposed visits through time 24 -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

/-- The first seven records are the same ones used in the time-12 comparison. -/
def thirteen : List Report := Nominal.list ++
  [Nominal.entry .ac 146175337364297082325696713620145900 226319432604487355646267232747559,
   Nominal.entry .bc 158299405001232295562388778101308068 414794524874503575084075187417,
   Nominal.entry .ac 170009920219138459621438273895711675 261894106079011483042188096739389,
   Nominal.entry .bc 198069489129330269230827389151715574 207927423097598597221601059033570,
   Nominal.entry .ac 217899171281766021220863776109674175 418825177665408442011742871572129,
   Nominal.entry .bc 229658488843378256303930462472635482 17545745554209015442700960289452]

def time24 : Survey :=
  ⟨24,thirteen,
    ![0, 1323765559/536870912, 935431499/268435456, 703352433/134217728,
      270813819/33554432, 4997503883/536870912, 365041607/33554432,
      7097351387/536870912, 1032176637/67108864, 4398355583/268435456,
      9908279539/536870912, 5592866599/268435456, 12064468659/536870912, 24]⟩

lemma time24_size : time24.marks.length = 13 := rfl

theorem order : time24.marks.map Report.label =
    [.bc,.ac,.bc,.ac,.bc,.ac,.bc,.ac,.bc,.ac,.bc,.ac,.bc] := by decide +kernel

end Newton.Extended

end ThreeBody.Space
