import LevelListFinal

/-! Eight independent readings lift to real states on a nonempty open set of parameters. -/
namespace Three.LevelChart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {f : Phase} {r : Snapshot}


abbrev Coord := Fin 8 → ℝ
abbrev Test := MvPolynomial (Fin 8) ℝ

def lift (m : Data) (h : ℝ) (ℓ : V ℝ) (w : Coord) (r : Snapshot) :=
  r ∈ m.shell h ℓ ∧ observe (relative r) area2 ≠ 0 ∧ observe (relative r) radialY ≠ 0 ∧
    ∀ i, observe (relative r) (full m i) = w i

def feasibleSet (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  {w : Coord | ∃ r, lift m h ℓ w r}

theorem feasible_open (m : Data) (h : ℝ) (ℓ : V ℝ) :
    ∃ z, feasibleSet m h ℓ ∈ 𝓝 z := by
  obtain ⟨A⟩ := axes ℓ
  obtain ⟨t,k⟩ := feasible m h A
  let x := t • A.i
  let y := A.j
  let z : Fin 8 → ℝ := ![x 0,x 1,x 2,y 0,y 1,y 2,0,0]
  let X := fun w : Fin 8 → ℝ => (![w 0,w 1,w 2] : V ℝ)
  let Y := fun w : Fin 8 → ℝ => (![w 3,w 4,w 5] : V ℝ)
  have u : ContinuousAt X z := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [X] <;> exact (continuous_apply _).continuousAt
  have v : ContinuousAt Y z := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Y] <;> exact (continuous_apply _).continuousAt
  have g : Accept m h ℓ (X z) (Y z) (z 6) (z 7) := by
    rw [show X z=x by funext i;fin_cases i <;> rfl,show Y z=y by funext i;fin_cases i <;> rfl]
    exact k
  have c := nearby u v (continuous_apply 6).continuousAt (continuous_apply 7).continuousAt g
  refine ⟨z,?_⟩
  filter_upwards [c] with w kw
  obtain ⟨r,b⟩ := (show Accept m h ℓ (X w) (Y w) (w 6) (w 7) from kw).lift
  refine ⟨r,b.shell,b.area,b.radial,?_⟩
  intro i
  fin_cases i
  · exact congrFun b.rx 0
  · exact congrFun b.rx 1
  · exact congrFun b.rx 2
  · exact congrFun b.ry 0
  · exact congrFun b.ry 1
  · exact congrFun b.ry 2
  · exact b.ra
  · exact b.rb

end
end Three.LevelChart
