import ApsisRayRadial

/-! Change the radial speed while fixing the direction. Then specialize that direction to any point satisfying its equations. -/
namespace Three.ApsisRay
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial ApsisEnergy LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E} {c : ℝ →+* E}
  {m : Data} {h t k : ℝ} {b r : Snapshot} {S : Set Snapshot}


theorem at_ray [LinearOrder E] [IsStrictOrderedRing E] {Q V₀ : V E} {K L : E}
    {n v : V ℝ} (a : Hodograph.Motion D K L Q V₀ 0) (k : ∀ r, D (c r)=0)
    (l : Place.Link c (RingHom.id ℝ)) (u : l.vec Q n)
    (g : ∃ d : ℝ, v=d • n) :
    ∃ J : Place.Link c c, J.vec Q (c ∘ n) ∧ J.vec V₀ (c ∘ v) := by
  obtain ⟨f,z,y,i⟩ := signed a
  obtain ⟨d,rfl⟩ := g
  obtain ⟨w,b,j⟩ := Place.freely (c:=c) ⟨a.law,k⟩ i (c d)
  have o : w.vec Q Q := fun i => b _ (congrFun f i)
  have h : (l.comp (reals c)).vec Q (c ∘ n) := l.next _ u (fun _ => rfl)
  have s := w.next _ o h
  refine ⟨_,s,?_⟩
  rw [y,smap]
  exact (w.comp _).scale ⟨_,j,(l.comp (reals c)).const d⟩ s

lemma first (φ : Phase →+* E) : φ ∘ N=Place.unit φ .x := by
  rw [N,smap,Fibre.inverse]
  rfl

lemma read (a : m.Valid b) : LineKepler.bearing b=Place.bearing .x b.1.pair := by
  rw [←read_N a,first,Place.shot a]

lemma zero (a : b∈ApsisEnergy.locus m t h 0) : LineKepler.moment b=0 := by
  change x b.1.pair ×₃ x b.2.pair=0
  rw [a.2.spin a.1,Ruler.spin,smul_zero,smul_zero]

end
end Three.ApsisRay
