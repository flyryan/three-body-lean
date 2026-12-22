import PlaneRatioSection

/-! A continuous function whose level sets project algebraically into every transverse space must be constant. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


variable {U : Set Coord} {F : Coord → ℝ}

def small (U : Set Coord) (F : Coord → ℝ) :=
  ∀ t : ℝ, ∀ i : Fin 6, ∀ c : Short, ∃ f : MvPolynomial (Fin 5) ℝ,
    f ≠ 0 ∧ ∀ w ∈ U, F w = t → eval (drop i c w) f = 0

lemma no_increase (o : IsOpen U) (u : Convex ℝ U) (b : ∀ x ∈ U, ContinuousAt F x)
    (d : small U F) (p : x ∈ U) (q : y ∈ U) : ¬ F x < F y := by
  intro l
  obtain ⟨t,a,r⟩ := exists_between l
  obtain ⟨i,c,k⟩ := choose (show x ≠ y from fun e => l.ne (congrArg F e))
  obtain ⟨f,z,m⟩ := d t i c
  apply z
  apply Frame.independent (s:={v | ∃ w ∈ U, F w = t ∧ drop i c w = v})
    (section_at o u b p q a r i c k)
  rintro _ ⟨w,j,v,rfl⟩
  exact m w j v

theorem flat_value (o : IsOpen U) (u : Convex ℝ U) (b : ∀ x ∈ U, ContinuousAt F x)
    (d : small U F) (p : x ∈ U) (q : y ∈ U) : F x = F y :=
  le_antisymm (le_of_not_gt (no_increase o u b d q p)) (le_of_not_gt (no_increase o u b d p q))

end
end Three.PlaneRatio
