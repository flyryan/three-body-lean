import RayCycleFinal

/-! The condition that all four relative vectors are parallel is unchanged by a cyclic permutation. -/
namespace Three.RayLabels
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 

theorem axis (h : m.Valid r) (k : LineLaunch.AlongLine (state r)) :
    LineLaunch.AlongLine r := by
  have j:=CycleMass.valid h
  let e:=Ruler.x (state r).1.pair
  have z : e ≠ 0 := Ruler.x_ne j
  have u (n : V ℝ) (a : n ⋆₃ e=0) :
      Ruler.x r.1.pair ⋆₃ n=0 ∧ Ruler.y r.1.pair ⋆₃ n=0 ∧
      Ruler.x r.2.pair ⋆₃ n=0 ∧ Ruler.y r.2.pair ⋆₃ n=0 :=
    CycleMass.plane (CycleMass.plane (LineLaunch.in_plane_of_line j k a))
  obtain ⟨i,I⟩ := LineLaunch.along z (e:=Ruler.x r.1.pair) fun n a=>(u n a).1
  obtain ⟨j,J⟩ := LineLaunch.along z (e:=Ruler.y r.1.pair) fun n a=>(u n a).2.1
  obtain ⟨k,K⟩ := LineLaunch.along z (e:=Ruler.x r.2.pair) fun n a=>(u n a).2.2.1
  obtain ⟨l,L⟩ := LineLaunch.along z (e:=Ruler.y r.2.pair) fun n a=>(u n a).2.2.2
  change Ruler.x r.1.pair ×₃ Ruler.y r.1.pair=0 ∧
    Ruler.x r.1.pair ×₃ Ruler.x r.2.pair=0 ∧ Ruler.x r.1.pair ×₃ Ruler.y r.2.pair=0
  rw [I,J,K,L]
  simp only [scaled_cross,cross_scaled,cross_self,smul_zero,and_self]

end
end Three.RayLabels
