import CollinearCost

/-! The velocity count is exactly one or zero over the positions, including straight families with unequal masses. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {r : Snapshot} {i : Fin 3} {u v : Idx} {P : Ideal Phase}

open MvPolynomial


lemma first (i : Fin 3) (g : m.Valid r) : observe (relative r) (Xcol i)=Ruler.x r.1.pair i :=
  congrFun (read_q g) (.inl i)

lemma held (s : S ⊆ m.shell h 0) (f : Ruler.Fixed S) (i : Fin 3) (u : Idx) :
    row i u∈equationsOf S := by
  rintro _ ⟨r,k,rfl⟩
  obtain ⟨_,a,b⟩ := f r k
  obtain ⟨c,d⟩ := tilt_real (Ruler.x_ne (s k).1) a
  obtain ⟨e,g⟩ := tilt_real (Ruler.x_ne (s k).1) b
  have x (j) : observe (relative r) (velocity (.inl j))=c*Ruler.x r.1.pair j :=
    (congrFun (read_v (s k).1) (.inl j)).trans (congrFun d j)
  have y (j) : observe (relative r) (velocity (.inr j))=e*Ruler.x r.1.pair j :=
    (congrFun (read_v (s k).1) (.inr j)).trans (congrFun g j)
  rw [row,map_sub,map_mul,map_mul,first _ (s k).1,first _ (s k).1]
  cases u <;> simp only [atBase,axisIndex,Sum.elim_inl,Sum.elim_inr,id_eq,x,y] <;> ring

theorem lower (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime) (f : Ruler.Fixed S) :
    (positionEquations S).height+5≤(cartEquations S).height := by
  have v : ∀ r∈S,m.Valid r := fun _ i => (s i).1
  have g : S.Nonempty := by
    by_contra k
    exact p.one_notMem (fun r i => (k ⟨r,i⟩).elim)
  obtain ⟨r,l⟩ := g
  obtain ⟨i,b⟩ := Function.ne_iff.mp (Ruler.x_ne (s l).1)
  rw [cartesian_count v,Tilt.proj_eq v]
  refine cost ((same_prime s).mp p) (joint_le.mp (level_below s)).1 (i:=i) ?_ (held s f i)
  exact fun w => b ((first i (s l).1).symm.trans (w _ (Set.mem_image_of_mem relative l)))

end
end Three.Collinear
