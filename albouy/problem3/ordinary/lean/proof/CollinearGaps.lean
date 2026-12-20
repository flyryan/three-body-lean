import CollinearSplit

/-! Specialize the two positive adjacent lengths, holding the directed line fixed. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


lemma gaps [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h 0 S φ) (a : Axes t S) (d : Same φ σ)
    (u : m.Persists S) (n : ¬algebraicRates S) {U : V ℝ} (l : ray S U)
    (b c : ℝ) :
    ∃ L : Link (φ.comp sc) (RingHom.id ℝ), L.vec (Place.unit φ .x) U ∧
      L.rel (φ (rootVar .x)) b ∧ L.rel (φ (rootVar .y)) c := by
  obtain ⟨D,F,g,p,⟨g₁,_,g₂⟩,f₁,f₂,f₃⟩ := splits w a d u n
  obtain ⟨L,r,hb⟩ := freely g g₁ (φ (sc b))
  obtain ⟨M,s,hc⟩ := freely p f₁ (φ (sc c))
  obtain ⟨N,e⟩ := fromRay w l
  refine ⟨M.comp (L.comp N),fun j => ⟨_,s _ (congrFun f₃ j),_,r _ (congrFun g₂ j),e j⟩,
    ⟨_,s _ f₂,_,hb,N.const b⟩,_,hc,_,L.const c,N.const c⟩

lemma reassemble {x : Point} (d : Same φ σ) (o : Order σ x)
    (e : k.vec (Place.unit φ .x) (bearing .x x)) (j : Edge) :
    k.vec (Place.unit φ j) (bearing j x) := by
  rw [d j,o j]
  exact k.scale (k.const (σ j)) e

lemma undo {x : Point} (j : Edge) (e : k.vec (Place.unit φ j) (bearing j x))
    (z : k.rel (φ (rootVar j)) (dist x j)) (c : dist x j≠0) :
    k.vec (B j (φ ∘ position)) (B j x) := by
  have l := k.scale z e
  rw [Place.unit,bearing,unnorm _ (Place.radius _ _),unnorm _ c] at l
  exact l

end
end Three.Collinear
