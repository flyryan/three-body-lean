import ApsisRayAxis

/-! All velocities and radii compatible with one algebraic direction occur on a prime radial family. -/
namespace Three.ApsisRay
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial ApsisEnergy LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E} {c : ℝ →+* E}
  {m : Data} {h t k : ℝ} {b r : Snapshot} {S : Set Snapshot}


theorem lift [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h 0 S φ)
    (a : S ⊆ ApsisEnergy.locus m t h 0) (p : m.Persists S)
    (j : b∈ApsisEnergy.locus m t h 0) (u : Collinear.ray S (LineOrbit.direction b)) :
    RingHom.ker φ≤RingHom.ker (observe (relative b)) := by
  have k := j.2.central j.1.1
  have y : ∀ z∈S, Alike m z t := fun _ i => (a i).2
  obtain ⟨D,d,f⟩ := w.flow p
  have q := dynamics w k y d f
  rw [ApsisFamily.H_at w a,Ruler.spin,smul_zero,smul_zero,
    show scalar φ ∘ (0 : V ℝ)=0 from funext fun _ => map_zero _] at q
  have z : ∀ r, D (scalar φ r)=0 := fun r => by
    change D (φ (sc r))=0
    rw [f,m.dsc,map_zero]
  obtain ⟨l,v⟩ := Collinear.fromRay w u
  have r : l.vec (φ ∘ N) (bearing b) := by rw [first,read j.1.1]; exact v
  have d : ∃ s : ℝ, x b.2.pair=s • bearing b := by
    rw [read j.1.1]
    exact (Collinear.parallel j.1.1).mp (zero j)
  obtain ⟨J,e,o⟩ := at_ray q z l r d
  have g := ApsisFamily.radius_at j.1.1 k.attractive.ne' (ApsisFamily.E_at w a j) J o
  have x₀ := J.scale g e
  rw [original,←smap,LineKepler.expand j.1.1] at x₀
  exact LineFiber.accept w y j.1.1 j.2 x₀ o g

end
end Three.ApsisRay
