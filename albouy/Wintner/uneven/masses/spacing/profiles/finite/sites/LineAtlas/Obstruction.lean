module

public import LineAtlas.Shift
public import LineGrid.All

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open LineLanes

variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}

lemma corner [CharP (FieldAt A) 31] (p : Pair A x) (q : Pair A y)
    (h : solves (entry p q 15 12) cases31) : False := by
  have a:=vanish h (j:=0) (by decide)
  have b:=vanish h (j:=15) (by decide)
  have c:=vanish h (j:=192) (by decide)
  have d:=vanish h (j:=207) (by decide)
  norm_num [entry,mono] at a b c d
  rcases p.full with f|f <;> rcases q.full with g|g <;> tauto

/-- There is no simultaneous zero of the three projected volumes.
This includes parameters at which the valuation has a pole in either
or both variables. -/
theorem no_common {G : Frame} (h : Chart G) (g : G.Good x y)
    (a : LineArea.test g.axes 8=0) (b : LineArea.test g.axes 9=0)
    (c : LineArea.test g.axes 10=0) : False := by
  obtain ⟨A,_,k⟩:=h
  obtain ⟨p⟩:=exists_pair A x
  obtain ⟨q⟩:=exists_pair A y
  apply corner p q
  intro r u
  simp only [cases31,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl
  · exact columns_zero k check8 g p q a
  · exact columns_zero k check9 g p q b
  exact columns_zero k check10 g p q c

theorem impossible {G : Frame} (h : Chart G) : ¬G.Zero := by
  rintro ⟨_,_,g,v⟩
  exact no_common h g (v 8) (v 9) (v 10)

end

end LineAtlas
