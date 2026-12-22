module

public import LineEven.Corners
public import LineGrid.Box

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open LineGrid (shifts)
open LineLanes

def cases31 : List Bundle :=
  [(p8,shifts 8),(p9,shifts 9),(p10,shifts 10)]

def keys31 : List ℕ := [0,192]

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

/-- The two constant-direction moments suffice for an integral direction. -/
lemma two : clean (table cases31) (width (table cases31)) keys31 :=
  proof (n:=208) (u:=columns) rfl (by decide +kernel)

theorem vanish {K : Type} [Field K] [CharP K 31] {x : ℕ → K} (h : solves x cases31)
    {j : ℕ} (b : j∈keys31) : x j=0 := by
  have m : Killed x := by
    intro i
    rw [nsmul_eq_mul,CharP.cast_eq_zero K 31,zero_mul]
  have g : good cases31=true:=by decide +kernel
  apply two m _ (by decide +kernel) _ b
  intro r hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  exact fun i hi => encoded m (List.all_eq_true.mp g p hp) (h p hp i hi)

end

end LineEven
