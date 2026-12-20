import PlaneRatioReject

/-! A common extra identity forces a proper five-coordinate projection of the starting readings. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


open _root_.Three.RealPhase.Data.Radial

def tests (m : Data) (A : Axes n) (i : Fin 6) (c : Short) (j : Fin 5) :=
  flat m A (i.succAbove j) - sc (c j) * flat m A i

theorem ordinary (m : Data) (A : Axes n) (i : Fin 6) (c : Short) :
    Ordinary (tests m A i c) := by
  intro j
  exact cartIn.range.sub_mem (PlaneRead.ordinary m A _)
    (cartIn.range.mul_mem (ordinary_real _) (PlaneRead.ordinary m A _))

lemma read_tests (k : lift m h ℓ A w r) (i : Fin 6) (c : Short) :
    readings (tests m A i c) r = drop i c w := by
  rw [←k.2.2.2]
  funext j
  change observe (relative r) (tests m A i c j) = _
  rw [tests,map_sub,map_mul,read_scalar k.1.1.1]
  rfl

theorem obstruction {V : Set Coord} (a : compatible n ℓ)
    (b : ∀ u ∈ V, ready m h ℓ A u)
    (z : ∀ u ∈ V, f ∈ Trace.ideal m (PlanePath.flight m h ℓ A u))
    (v : f ∉ equationsOf (slice m h ℓ n)) (i : Fin 6) (c : Short) :
    ∃ F : MvPolynomial (Fin 5) ℝ, F ≠ 0 ∧ ∀ u ∈ V, eval (drop i c u) F = 0 := by
  let T := PlanePath.flight m h ℓ A '' V
  have s : T ⊆ slice m h ℓ n := by
    rintro _ ⟨u,j,rfl⟩
    exact (PlanePath.lifted a (b u j)).1.1
  have d : ∀ r ∈ T, f ∈ Trace.ideal m r := by
    rintro _ ⟨u,j,rfl⟩
    exact z u j
  obtain ⟨F,x,t⟩ := PlaneRead.five s a.1 d v (ordinary m A i c)
  refine ⟨F,x,?_⟩
  intro u k
  rw [←read_tests (PlanePath.lifted a (b u k)).1 i c]
  exact t _ ⟨u,k,rfl⟩

end
end Three.PlaneRatio
