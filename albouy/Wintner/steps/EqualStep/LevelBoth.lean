module

public import EqualStep.LevelTest
public import EqualStep.LevelLast
public import EqualStep.LevelBothTable

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Both
def panel : Site := ⟨2^1200,[32]⟩
def x := unit panel 1
def y := unit panel 32
def unitFactor := multiplier panel y 8 1

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

theorem first : syzygy panel x y j6v00 pen left0 right0 cont0 unitFactor elim0=true :=
  by decide +kernel

theorem second : syzygy panel x y j6v00 last left1 right1 cont1 unitFactor elim1=true :=
  by decide +kernel

theorem inverse : Reject.checkMod 1200 101 elim0 elim1 mu mv mc=true := by decide +kernel

theorem apart {t r : ℝ} (h : 0<r) (e : r≠1) (k : eval t r j6v00=0)
    (a : eval t r pen=0) (b : eval t r last=0) : False := by
  obtain ⟨i,j⟩:=points (m:=32) (2^1200) (by decide) t r
  have q:=multiplier_ok j 8 1
  have z:=factor_ne h e 8 1
  have l:=eliminate i j q first k a (by decide) z
  have u:=eliminate i j q second k b (by decide) z
  let _ : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
  exact Reject.incompatible inverse (by decide +kernel) (by decide +kernel) l u
end Level.Both

end EqualStep.Pack
