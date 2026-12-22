import LevelChartAvoid

/-! Any countable family of proper algebraic exceptions leaves a Zariski dense set of physical launches. -/
namespace Three.LevelChart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {f : Phase} {r : Snapshot}


theorem jointly {A B : Coord → Prop} (a : typical A) (b : typical B) :
    typical fun w => A w ∧ B w := by
  obtain ⟨S,o,d,x,k⟩ := a
  obtain ⟨V,c,u,y,l⟩ := b
  refine ⟨S ∩ V,o.inter c,?_,x.and y, fun w g => ⟨k w g.1,l w g.2⟩⟩
  exact d.inter_of_Gδ o c u

def widespread (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Snapshot → Prop) :=
  typical fun w => ∀ r, lift m h ℓ w r → P r

theorem outside {P : Snapshot → Prop} (a : widespread m h ℓ P)
    (v : f ∉ equationsOf (m.shell h ℓ)) :
    ∃ w r, lift m h ℓ w r ∧ P r ∧ observe (relative r) f ≠ 0 := by
  obtain ⟨z,k⟩ := feasible_open m h ℓ
  obtain ⟨w,⟨u,j⟩,t,g⟩ := (jointly a (avoid (b:=fun _ : Unit => f) (fun _ => v))).meet k
  exact ⟨w,u,j,t u j,g u j ()⟩

theorem zariski {P : Snapshot → Prop} (a : widespread m h ℓ P) :
    equationsOf {r ∈ m.shell h ℓ | P r} = equationsOf (m.shell h ℓ) := by
  refine le_antisymm ?_ ?_
  · intro f g
    by_contra b
    obtain ⟨_,r,u,k,t⟩ := outside a b
    exact t (g _ ⟨r,⟨u.1,k⟩,rfl⟩)
  · rintro f g _ ⟨r,u,rfl⟩
    exact g _ ⟨r,u.1,rfl⟩

theorem choose {P : Snapshot → Prop} (a : widespread m h ℓ P) :
    ∃ w r, lift m h ℓ w r ∧ P r := by
  obtain ⟨z,k⟩ := feasible_open m h ℓ
  obtain ⟨w,⟨u,j⟩,t⟩ := typical.meet a k
  exact ⟨w,u,j,t u j⟩

end
end Three.LevelChart
