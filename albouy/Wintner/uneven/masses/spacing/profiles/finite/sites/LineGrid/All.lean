module

public import LineGrid.Column0
public import LineGrid.Column1
public import LineGrid.Column2
public import LineGrid.Column3
public import LineGrid.Column4
public import LineGrid.Column5
public import LineGrid.Column6
public import LineGrid.Column7
public import LineGrid.Column8
public import LineGrid.Column9
public import LineGrid.Column10

@[expose] public section
namespace LineGrid
noncomputable section
open LineSite
open LineLanes

lemma grid (i : Fin 11) (j : Fin 6) : sample i j = expected i j := by
  fin_cases i
  · exact grid_0 j
  · exact grid_1 j
  · exact grid_2 j
  · exact grid_3 j
  · exact grid_4 j
  · exact grid_5 j
  · exact grid_6 j
  · exact grid_7 j
  · exact grid_8 j
  · exact grid_9 j
  · exact grid_10 j

theorem check8 : Certificate 8 p8 := by
  refine ⟨by decide,by decide +kernel,?_⟩
  intro i j
  exact congrArg Prod.fst (grid i j)

theorem check9 : Certificate 9 p9 := by
  refine ⟨by decide,by decide +kernel,?_⟩
  intro i j
  exact congrArg (fun r=>r.2.1) (grid i j)

theorem check10 : Certificate 10 p10 := by
  refine ⟨by decide,by decide +kernel,?_⟩
  intro i j
  exact congrArg (fun r=>r.2.2) (grid i j)

end

end LineGrid
