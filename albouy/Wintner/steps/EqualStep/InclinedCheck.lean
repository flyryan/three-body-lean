module

public import EqualStep.InclinedRows
public import EqualStep.InclinedDual
public import EqualStep.Combination

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Inclined
def bin : Site := ⟨2^768,[10]⟩
def m0 := unit bin 1
def t0 := unit bin 10
def divisor := power bin (high bin t0) 12

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem nine : syzygy bin m0 t0 row8 row9 left0 right0 cont0 divisor elim0 = true :=
  by decide +kernel
theorem ten : syzygy bin m0 t0 row8 row10 left1 right1 cont1 divisor elim1 = true :=
  by decide +kernel
end Inclined

end EqualStep.Pack
