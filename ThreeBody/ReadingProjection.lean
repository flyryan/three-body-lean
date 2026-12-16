module

public import ThreeBody.ReadingSource
public import ThreeBody.ReadingData

/-! # Relating all 3,850 coefficients to the forward and inverse tests -/
@[expose] public section
namespace ThreeBody.Recovery.Stored

def timeRow (k : Fin 7) := entry original (2*k.val) source0
def distanceRow (k : Fin 7) := entry original (2*k.val+1) source0

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem summaries (k : Fin 7) :
    DataOf (timeRow k) (Seven.Cube.time k) ∧
    DataOf (distanceRow k) (Seven.Cube.distance k) :=
  (show ∀ i : Fin 7, DataOf (timeRow i) (Seven.Cube.time i) ∧
    DataOf (distanceRow i) (Seven.Cube.distance i) by decide +kernel) k

lemma same (a b : Data) (h : a.linear=b.linear ∧ a.quad=b.quad ∧
    a.e₁=b.e₁ ∧ a.e₂=b.e₂ ∧ a.tail=b.tail) : a=b := by
  cases a
  cases b
  simp_all

theorem reduced : reduce original = readings := by
  apply same
  decide +kernel

end ThreeBody.Recovery.Stored
