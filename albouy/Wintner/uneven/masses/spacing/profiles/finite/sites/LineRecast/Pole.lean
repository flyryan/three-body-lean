module

public import LineRecast.Witness

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LinePack

def pole : Proof := ⟨
  [(0,2),(1,11),(2,28),(3,26),(4,54),(5,5),(6,13),
   (7,46),(8,8),(9,5),(10,22),(11,42),(12,64),(13,11),
   (14,45),(15,29),(16,18),(17,3),(18,35),(19,61),(20,42),
   (21,64),(22,37),(23,17)],
  [(0,52),(1,18),(2,15)],
  []⟩

def row : EqualStep.Pack.Site := ⟨2^736,[]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6500 in
theorem pole_check :
    limited pole (values false (atom row 1 1) (scalar row 1) 0)
      (scalar row 1) 40=true := by decide +kernel

theorem no_pole {K : Type} [Field K] [CharP K 67] (a : K) : ¬ Pass false a 1 0 := by
  intro w
  exact one_ne_zero ((fit (only_var (s:=row) a rfl) sound_one (zero row [a]) w).close
    sound_one pole_check)

end

end LineRecast
