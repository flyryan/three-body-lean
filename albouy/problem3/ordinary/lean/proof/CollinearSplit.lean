import CollinearAxes

/-! Vary the two adjacent gaps independently while holding the oriented line still. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma variation (w : Ruler.At m h 0 S φ) (a : Axes t S) (d : Same φ σ)
    (u : m.Persists S) (n : ¬algebraicRates S) (z : Idx → E)
    (v : Row (Place.unit φ .x) z) :
    ∃ D, Delta (φ.comp sc) D ∧ D ∘ φ ∘ position=z := by
  have f (j) : ∃ b : E, Place.unit φ .x=b • Axial.axis t j (φ ∘ position) := by
    obtain ⟨b,i⟩ := d.multiple a w j
    rw [direction,hom] at i
    exact ⟨b,i⟩
  exact a.moves w u n z (Place.follows (p:=fun _ => Place.unit φ .x) f (v.along t))

def Stretching (φ : Phase →+* E) (D : E → E) (j l : Edge) :=
  D (φ (rootVar j))≠0 ∧ D (φ (rootVar l))=0 ∧ D ∘ Place.unit φ .x=0

lemma splits (w : Ruler.At m h 0 S φ) (a : Axes t S) (d : Same φ σ)
    (u : m.Persists S) (n : ¬algebraicRates S) :
    ∃ D F, Delta (φ.comp sc) D ∧ Delta (φ.comp sc) F ∧
       Stretching φ D .x .y ∧ Stretching φ F .y .x := by
  have o : ∃ b : E, (0:V E)=b • Place.unit φ .x := ⟨0,(zero_smul _ _).symm⟩
  obtain ⟨D,g,v⟩ := variation w a d u n (pack (B .x (φ ∘ position)) 0) ⟨d.row.1,o⟩
  obtain ⟨F,l,i⟩ := variation w a d u n (pack 0 (B .y (φ ∘ position))) ⟨o,d.row.2⟩
  have b (j) := (diffB g.law j (φ ∘ position)).trans (congrArg (B j) v)
  have c (j) := (diffB l.law j (φ ∘ position)).trans (congrArg (B j) i)
  have x := (b .x).trans (one_smul E (B .x (φ ∘ position))).symm
  have y := (c .y).trans (one_smul E (B .y (φ ∘ position))).symm
  have p := lengthRate g.law (Place.radius φ .x) (base2 φ .x) x
  have q := lengthRate l.law (Place.radius φ .y) (base2 φ .y) y
  have z := Place.held (φ:=φ) (t:=.x) l.law (c .x)
  exact ⟨D,F,g,l,⟨p.trans_ne ((one_mul _).trans_ne (Place.radius φ .x)),
    (Place.held (φ:=φ) (t:=.y) g.law (b .y)).1, Place.still g.law (Place.radius φ .x) p x⟩,
    q.trans_ne ((one_mul _).trans_ne (Place.radius φ .y)),z⟩

end
end Three.Collinear
