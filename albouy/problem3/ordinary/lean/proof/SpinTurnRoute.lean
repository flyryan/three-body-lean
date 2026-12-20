import SpinTurnReflect

/-! An independent change of scale for the height makes the two orientations compatible with the same assignment procedure. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma const (g : ℝ →+* E) (d : Delta g F) (v : V ℝ) : F ∘ (g ∘ v)=0 :=
  funext fun _ => d.fixed _

lemma common (l : o≠0) (p : x ×₃ o=0) (q : y ×₃ o=0) : x ×₃ y=0 := by
  have v (a : V E) (b : a ×₃ o=0) : ∃ c : E, a=c • o :=
    Symmetry.Gram.Coordinates.proportional (by rw [cross_flip,b,neg_zero]) (Umbilic.pos l).ne'
  obtain ⟨a,rfl⟩ := v x p
  obtain ⟨b,rfl⟩ := v y q
  rw [scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

lemma moving_base (d : Delta g F) (f : Delta g D) (l : o≠0)
    (j : F ∘ o=0) (p : (g ∘ W) ⋆₃ (g ∘ W)=1) (q : x ⋆₃ x=1)
    (u : o ⋆₃ (g ∘ W)=0) (v : o ⋆₃ x=0) (b : x ×₃ (F ∘ x)≠0)
    (w : D ∘ x=0) (y₀ : y≠0) (k : D ∘ y=y)
    (r : y ×₃ o=0) (s : (g ∘ T) ×₃ o=0) :
    ∃ L : Link g g, L.vec x (g ∘ W) ∧ L.vec y (g ∘ T) := by
  obtain ⟨c,h⟩ := Symmetry.Gram.Coordinates.proportional (common l r s) (Umbilic.pos y₀).ne'
  obtain ⟨L,A,B⟩ := Place.vary f w k y₀ c
  obtain ⟨K,C⟩ := turn d j (const _ d _) l p q u v b
  rw [←h] at B
  exact ⟨L.comp K,L.next K A C,L.next K B (K.refl T)⟩

lemma moving_height (d : Delta g F) (f : Delta g D) (l : o≠0)
    (j : F ∘ o=0) (x₀ : x≠0) (k : D ∘ x=x) (u : o ⋆₃ (g ∘ T)=0)
    (v : o ⋆₃ x=0) (b : x ×₃ (F ∘ x)≠0) :
    ∃ L : Link g g, L.vec x (g ∘ T) := by
  by_cases z : g ∘ T=0
  · obtain ⟨K,_,p⟩ := Place.vary f (dif_zero f.law) k x₀ 0
    rw [zero_smul] at p
    rw [z]
    exact ⟨K,p⟩
  obtain ⟨K,c,i,_⟩ := aim d j (const _ d _) l z u v b
  obtain ⟨L,_,e⟩ := Place.vary f (dif_zero f.law) k x₀ c
  exact ⟨L.comp K,L.next K e i⟩

end
end Three.SpinTurn
