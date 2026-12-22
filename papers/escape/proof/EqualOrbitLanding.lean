import EqualOrbitColumns

/-! Recover every physical target by specialization of the first edge, including a radial or stationary target. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem land [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (p : m.Persists S) (a : ∀ z∈S,Target m r z) (i : Target m r b) :
    RingHom.ker φ ≤ RingHom.ker (observe (relative b)) := by
  have u:=measured w a i
  obtain ⟨D,d,f⟩:=w.flow p
  have z : ∀ c, D (scalar φ c)=0 := IsoCartesian.fixed f
  have g:=dynamics w (fun _ j=>(a _ j).lengths) d f
  obtain ⟨l,_,e,n⟩:=Hodograph.land g (u.anchor i.valid z) z
  have o:=reach_radius i.valid (positive m).ne' u l n
  have j:=l.scale o e
  rw [original,←smap,LineKepler.expand i.valid] at j
  exact accept w p a i j n o

theorem full (q : m.Valid r) (a : IsoEqual.test r) :
    b∈hull m r ↔ Target m r b := by
  have y : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨q,rfl,rfl⟩
  obtain ⟨T,k,_⟩:=Jacobi.generic (W:=relative '' hull m r) ((same_prime (level y)).mp (cart_prime y))
  have w : Ruler.At m _ _ (hull m r) (germAt T):=⟨level y,k⟩
  have d : ∀ z∈hull m r,Target m r z:=fun _ i=>necessary w q ((IsoEqual.exact_hull q).mpr a) i
  refine ⟨d _,fun i=>⟨i.valid,?_⟩⟩
  rw [←equations q,←w.kernel]
  exact land w (persistent m r) d i

end
end Three.EqualOrbit
