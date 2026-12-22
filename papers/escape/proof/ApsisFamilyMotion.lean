import ApsisFamilyRadius

/-! An orientation specialization between two Euler states lifts to their full phase coordinates. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


theorem lift [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h ℓ S φ) (a : S ⊆ ApsisEnergy.locus m t h ℓ)
    (g : ℓ≠0) (p : m.Persists S) (j : b∈ApsisEnergy.locus m t h ℓ)
    (l : Place.Link (scalar φ) (scalar φ))
    (o : l.vec (φ ∘ A (μ m t)) (scalar φ ∘ apsis m t b)) :
    RingHom.ker φ≤RingHom.ker (observe (relative b)) := by
  have c := j.2.central j.1.1
  have u : ∀ z∈S, Alike m z t := fun _ i => (a i).2
  obtain ⟨D,d,f⟩ := w.flow p
  have z : ∀ r, D (scalar φ r)=0 := fun r => by
    change D (φ (sc r))=0
    rw [f,m.dsc,map_zero]
  have y := dynamics w c u d f
  have k : φ ∘ LineKepler.H=scalar φ ∘ LineKepler.moment b :=
    (H_at w a).trans (congrArg (fun x => scalar φ ∘ x) (j.2.spin j.1).symm)
  have e : (φ ∘ LineKepler.H) ⋆₃ (φ ∘ LineKepler.H)≠0 := by
    rw [H_at w a,←map_dot]
    exact (map_ne_zero _).mpr (Umbilic.pos (spin_ne m t g)).ne'
  have v : (scalar φ ∘ bearing b) ⋆₃ (scalar φ ∘ bearing b)=1 := by
    rw [←map_dot,LineKepler.norm j.1.1,map_one]
  have r : (φ ∘ LineKepler.H) ⋆₃ (scalar φ ∘ bearing b)=0 := by
    rw [k,←map_dot,bearing,LineKepler.moment,dot_mul,cross_dot_l,mul_zero,map_zero]
  have i : (φ ∘ LineKepler.H) ⋆₃ (scalar φ ∘ x b.2.pair)=0 := by
    rw [k,←map_dot,LineKepler.moment,cross_dot_r,map_zero]
  have q : l.vec (φ ∘ LineKepler.H) (φ ∘ LineKepler.H) := by
    rw [k]
    exact fun _ => l.const _
  have a₀ : l.vec (Hodograph.eccentric (φ (sc (μ m t))) (φ ∘ N) (φ ∘ LineKepler.U)
        (φ ∘ LineKepler.H)) (Hodograph.eccentric (φ (sc (μ m t))) (scalar φ ∘ bearing b)
        (scalar φ ∘ x b.2.pair) (φ ∘ LineKepler.H)) := by
    rw [←eccentric_eval,k]
    have t₀ (x y : V ℝ) : scalar φ ∘ (x-y) = scalar φ ∘ x - scalar φ ∘ y :=
      funext fun _ => map_sub _ _ _
    rw [apsis,LineKepler.eccentric,Hodograph.eccentric,t₀,map_cross,smap] at o
    exact o
  obtain ⟨J,n,v'⟩ := ApsisMove.combined y e z v r i (funext fun _ => z _) (l.const _)
    q (fun _ => l.const _) a₀
  have b₀ := radius_at j.1.1 c.attractive.ne' (E_at w a j) J v'
  have x₀ := J.scale b₀ n
  rw [original,←smap,LineKepler.expand j.1.1] at x₀
  exact LineFiber.accept w u j.1.1 j.2 x₀ v' b₀

end
end Three.ApsisFamily
