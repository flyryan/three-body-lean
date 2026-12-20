import PoleFlatCycles

/-! The planar image satisfies all physical constraints. Six open measurements suffice for density. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}


theorem Plane.both (b : Plane l w.2) (j : l ×₃ p.L = 0) :
    l ⋆₃ p.Y w = 0 ∧ l ⋆₃ p.Vout w = 0 := by
  have d : l ⋆₃ p.tangent w.2 = 0 := by
    rw [Site.tangent,dot_mul,dot_cycle,b.outer j,dot_comm,dot_zero,mul_zero]
  constructor
  · rw [Site.Y,dot_mul,b.ray j,mul_zero]
  · rw [Site.Vout,dot_add,dot_mul,b.ray j,dot_mul,d,mul_zero,mul_zero,add_zero]

theorem Plane.inside (b : Plane l w.2) (j : l ×₃ p.L = 0) (k : p.Legal w) :
    p.hit w ∈ PlaneGap.slice p.m p.h p.L l := by
  refine ⟨k.enter,?_⟩
  obtain ⟨f,g⟩ := b.both (w:=w) j
  simp only [Frame.inPlane,Site.hit,Site.first,Site.second]
  constructor
  · rw [dot_comm,b.1]
  constructor
  · rw [dot_comm,dot_sub,f,dot_mul,b.1,mul_zero,sub_zero]
  constructor
  · rw [dot_comm,b.2]
  rw [dot_comm,dot_sub,g,dot_mul,b.2,mul_zero,sub_zero]

open RealPhase in
theorem dense (a : PlaneGap.compatible l p.L)
    {S : Set RealPhase.Snapshot} (s : S ⊆ PlaneGap.slice p.m p.h p.L l)
    {v : Fin 6 → RealPhase.CartesianRing} (j : Patch.room S v) :
    RealPhase.equationsOf S = RealPhase.equationsOf (PlaneGap.slice p.m p.h p.L l) := by
  have e : (cartEquations S).height ≤ 6 := by
    simpa using Patch.cost j (k:=6) (by decide)
  have d := (cartesian_count (m:=p.m) (S:=S) (fun _ k => (s k).1.1)).symm.le.trans e
  obtain ⟨t,c⟩ := (PlaneGap.properties p.m p.h a).2.2.2.2
  apply le_antisymm _ (fun _ b _ k => b _ (Set.image_mono s k))
  by_contra q
  have b := lt_of_le_not_ge (show RealPhase.equationsOf (PlaneGap.slice p.m p.h p.L l)
      ≤ RealPhase.equationsOf S from fun _ i _ k => i _ (Set.image_mono s k)) q
  have ee : (7:ℕ∞) ≤ (RealPhase.equationsOf S).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J k => ?_
    have := k.1.1
    have m := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_lt_of_le b k.1.2)
    rwa [c,show (6:ℕ∞)+1=7 by norm_num] at m
  exact (by decide : ¬(7:ℕ∞)≤6) (ee.trans d)

end
end Three.PoleFlat
