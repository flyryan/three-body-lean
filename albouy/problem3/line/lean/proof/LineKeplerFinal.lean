import LineKeplerAnchor

/-! Recover the first position, velocity and radius at any compatible state. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


open Hodograph

lemma reach_radius [CharZero E] (a : m.Valid b) (u : k≠0)
    (i : Images φ k b) (l : Place.Link (scalar φ) (scalar φ))
    (z : l.vec (φ ∘ U) (scalar φ ∘ x b.2.pair)) :
    l.rel (φ R) (scalar φ (radius b)) := by
  have e : l.rel (Hodograph.energy (scalar φ k) (φ R) (φ ∘ U))
      (scalar φ (LineKepler.energy k b)) := by
    change l.rel (Hodograph.energy (φ (sc k)) (φ R) (φ ∘ U))
      (scalar φ (LineKepler.energy k b))
    rw [←mass_eval,i.E_at]
    exact l.const _
  have f := l.sub (l.dot z z) e
  rw [←map_dot (scalar φ),←map_sub (scalar φ)] at f
  have n := (map_ne_zero (scalar φ)).mpr (recover_size u (radius_ne a) (x b.2.pair)).1
  have j := l.div (l.times l.two (l.const k)) f n
  have r := (recover_size ((map_ne_zero (scalar φ)).mpr u) (size_ne φ) (φ ∘ U)).2
  rw [r] at j
  have e₀ := (recover_size u (radius_ne a) (x b.2.pair)).2
  rw [←e₀,map_div₀,map_mul,map_ofNat]
  exact j

theorem first_edge [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (p : m.Persists S) (b₀ : central m t)
    (d : ∀ z∈S, Same m t r z) (i : Same m t r b) :
    ∃ l : Place.Link (scalar φ) (scalar φ),
      l.vec (φ ∘ X) (scalar φ ∘ x b.1.pair) ∧
      l.vec (φ ∘ U) (scalar φ ∘ x b.2.pair) ∧ l.rel (φ R) (scalar φ (radius b)) := by
  have a := images w d i
  obtain ⟨D,y,f⟩ := w.flow p
  have z : ∀ r, D (scalar φ r)=0 := fun r => by
    change D (φ (sc r))=0
    rw [f,m.dsc,map_zero]
  have g := dynamics w b₀ (fun u j => (d u j).shape) y f
  obtain ⟨l,_,e,n⟩ := land g (a.anchor i.valid z) z
  have o := reach_radius i.valid b₀.attractive.ne' a l n
  have j := l.scale o e
  rw [original,←smap,expand i.valid] at j
  exact ⟨l,j,n,o⟩

end
end Three.LineKepler
