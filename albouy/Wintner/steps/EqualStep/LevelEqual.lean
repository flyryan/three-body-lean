module

public import EqualStep.LevelEnd
public import EqualStep.LevelEqualTable

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Equal
set_option exponentiation.threshold 512
def base : Site := ⟨2^384,[]⟩
def z := unit base 1
def one := constant base 1
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem initial : vanishes base (sub (mat base z one j6v00)
    (times base (sub z one) (lin base z low)))=true := by decide +kernel
theorem final : vanishes base (sub (mat base z one pen) (lin base z high))=true :=
  by decide +kernel
theorem modular : Reject.checkMod 384 101 low high mu mv mc=true := by decide +kernel

lemma only {t : ℝ} (g : eval t 1 j6v00=0) (f : eval t 1 pen=0) : t=1 := by
  have i : Sound base [t] z t := by
    apply (generator _ _ _).congr;simp [base,tag]
  have j : Sound base [t] one 1 := Sound.unit _ _
  have e:=(i.mat j j6v00).eq ((i.diff j).multiply (i.lin low)) initial
  have h:=(i.mat j pen).eq (i.lin high) final
  by_contra q
  let _ : Fact (Nat.Prime 101):=⟨by decide +kernel⟩
  have u:=(mul_eq_zero.mp (e.symm.trans g)).resolve_left (sub_ne_zero.mpr q)
  exact Reject.incompatible modular (by decide +kernel) (by decide +kernel) u (h.symm.trans f)

end Level.Equal

end EqualStep.Pack
