module

public import LineGrid.Corners

@[expose] public section
namespace LineGrid
noncomputable section
open scoped Matrix Classical
open LineSite


open LineLanes

def shifts (n : ℕ) : List ℕ :=
  (List.range 208).filter fun k=>k%16+2*(n-5)≤15 && k/16+(n-5)≤12

def cases31 : List Bundle :=
  [(p8,shifts 8),(p9,shifts 9),(p10,shifts 10)]

def keys31 : List ℕ := [0,15,192,207]

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

/-- Four coefficient identities suffice. They select the four possible
combinations of nonzero homogeneous coordinates of a point. -/
lemma four : clean (table cases31) (width (table cases31)) keys31 :=
  proof (n:=208) (u:=columns) rfl (by decide +kernel)

theorem vanish {K : Type} [Field K] [CharP K 31] {x : ℕ → K} (h : solves x cases31)
    {j : ℕ} (b : j∈keys31) : x j=0 := by
  have m : Killed x := by
    intro i
    rw [nsmul_eq_mul,CharP.cast_eq_zero K 31,zero_mul]
  have g : good cases31=true:=by decide +kernel
  apply four m _ (by decide +kernel) _ b
  intro r hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  exact fun i hi => encoded m (List.all_eq_true.mp g p hp) (h p hp i hi)

end

end LineGrid
