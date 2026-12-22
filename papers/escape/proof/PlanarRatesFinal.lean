import PlanarRatesPlane

/-! One sufficiently rich planar motion detects the entire class with two freely varying rates. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


theorem test (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) :
    (cartEquations S).height = (positionEquations S).height + 4 ↔
      ∃ n : V ℝ, ∃ r ∈ S, area r ≠ 0 ∧ PlanarAll.Physical m h ℓ n r := by
  rw [equivalent s p u c]
  constructor
  · rintro ⟨n,a,t⟩
    obtain ⟨r,j,b⟩ := PlanarAll.choose m h a
    exact ⟨n,r,t b.2.1,j,b⟩
  rintro ⟨n,r,i,_,b⟩
  exact ⟨n,b.1,b.2.2.2.2 S i u c⟩

theorem through (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S)
    (b : PlanarAll.Physical m h ℓ n r) (i : r ∈ S) :
    (cartEquations S).height = (positionEquations S).height + 4 ∧
    SpanSpace.saturated m h ℓ S ∧ wide m S ∧ ¬finiteRates S ∧
    (ℓ ≠ 0 → S = m.shell h ℓ ∨ S = slice m h ℓ n) := by
  have a := of_sheet s p u c b.1 (b.2.2.2.2 S i u c)
  have w := covers s p a
  exact ⟨(SpanSpace.sufficient s p a).2,a,w,excludes w,fun l => by
    rw [spinning m h b.1 l]
    exact SpanSpace.angular s l ⟨r,i⟩ a⟩

theorem restrict (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S)
    (d : ¬SpanSpace.saturated m h ℓ S) (a : compatible n ℓ) :
    8 ≤ (cartEquations (S ∩ slice m h ℓ n)).height := by
  have e : ¬equationsOf S ≤ equationsOf (slice m h ℓ n) := by
    intro k
    apply d
    apply of_sheet s p u c a
    rw [←Family.equal s c]
    exact fun _ i => ⟨i.1.1,k.trans (Family.vanishes i)⟩
  obtain ⟨f,j,y⟩ := Set.not_subset.mp
    (show ¬(equationsOf S : Set Phase) ⊆ equationsOf (slice m h ℓ n) from e)
  have z : m.Persists (S ∩ slice m h ℓ n) := by
    intro I Q W g b t i l v
    exact ⟨u g i l v.1,(PlaneGap.properties m h a).1 g i l v.2⟩
  exact PlaneGap.family Set.inter_subset_right a.1 z
    (Family.antitone Set.inter_subset_left j) y

theorem obstruction (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) (d : finiteRates S)
    (a : compatible n ℓ) {v : Fin 5 → Phase} (b : RealPhase.Data.Radial.Ordinary v) :
    ∃ F : MvPolynomial (Fin 5) ℝ, F ≠ 0 ∧ ∀ r ∈ S ∩ slice m h ℓ n, eval (readings v r) F = 0 := by
  have k := restrict s p u c (fun g => excludes (covers s p g) d) a
  exact PlaneRead.too_many (m:=m) (h:=h) (ℓ:=ℓ) (fun _ i => s i.1) b 7 (by simp)
    (lt_of_lt_of_le (by norm_num) k)

end
end Three.PlanarRates
