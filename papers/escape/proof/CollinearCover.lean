import CollinearClassify

/-! Order comparison of real position sets lifts to order comparison of the whole families. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


theorem Lines.maximal (d : Lines m h S σ J) (v : C ⊆ m.shell h 0) (l : m.Persists C) :
    C ⊆ S ↔ positions C ⊆ positions S := by
  refine ⟨fun i => Set.image_mono i,fun y => ?_⟩
  have a : Ruler.Straight C := by
    intro r i
    obtain ⟨x,j,b⟩ := y (show r.1∈positions C from ⟨r,i,rfl⟩)
    have g := (d.fixed _ j).1
    rw [area,b] at g
    exact g
  have f := a.fixed v (first_order (fun _ i => (v i).1) l)
  intro r i
  obtain ⟨⟨q,w⟩,j,e⟩ := y (Set.mem_image_of_mem Prod.fst i)
  change q=r.1 at e
  subst q
  have g := (d _).mp j
  exact (d r).mpr ⟨(v i).1,(v i).2.1,g.order,g.line,
    (parallel (v i).1).mp (f _ i).2.1,(parallel (v i).1).mp (f _ i).2.2⟩

theorem maximal (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5)
    (v : C ⊆ m.shell h 0) (l : m.Persists C) :
    C ⊆ S ↔ positions C ⊆ positions S := by
  by_cases a : Ruler.Straight S
  · obtain ⟨_,_,d,_⟩ := Collinear.reconstruct s p c a u k
    exact d.maximal v l
  have b : ∃ r∈S, area r≠0 := by by_contra! g;exact a g
  exact Place.maximal s p c b u k v l

end
end Three.Collinear
