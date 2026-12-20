import PlanarAllFinal

/-! Two simultaneous independent physical readings within a fixed position fibre. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


open PlanePath

def pair (m : Data) (q : Triple) (v : Triple) :=
  (observe (relative (q,v)) (az m),observe (relative (q,v)) (bz m))

def roomAt (m : Data) (S : Set Snapshot) (q : Triple) :=
  ∃ z : ℝ × ℝ, pair m q '' RealFibre.above S q ∈ 𝓝 z

def wide (m : Data) (S : Set Snapshot) :=
  ∀ f : R, f ∉ positionEquations S → ∃ q, eval q.pair f ≠ 0 ∧ roomAt m S q

lemma nearby_pair (k : Accept m h ℓ x y a b)
    (u : ∀ i j, Accept m h ℓ x y i j → state m h ℓ x y i j ∈ S) :
    roomAt m S (m.body (pack x y)) := by
  refine ⟨(a,b),?_⟩
  have t : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), Accept m h ℓ x y z.1 z.2 :=
    nearby continuousAt_const continuousAt_const continuous_fst.continuousAt
      continuous_snd.continuousAt k
  filter_upwards [t] with z g
  refine ⟨(state m h ℓ x y z.1 z.2).2,u _ _ g,?_⟩
  exact Prod.ext (selected g).1.ra (selected g).1.rb

lemma many {q : Triple} (k : roomAt m S q) : Set.Infinite (RealFibre.above S q) := by
  obtain ⟨z,d⟩ := k
  exact (infinite_of_mem_nhds z d).of_image _

theorem excludes (d : wide m S) : ¬finiteRates S := by
  rintro ⟨f,u,c⟩
  obtain ⟨q,t,b⟩ := d f u
  exact many b (c q t)

end
end Three.PlanarRates
