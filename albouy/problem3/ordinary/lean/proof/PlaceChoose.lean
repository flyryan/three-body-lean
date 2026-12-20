import PlaceActive

/-! Choosing the second velocity coordinate independently of a given change of positions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  [LinearOrder E] [IsStrictOrderedRing E] {u v : Idx → E} {a b : Idx → ℝ} {x : E} {y : ℝ}


theorem viaBasis (w : Ruler.At m h ℓ S φ) (A : Axes t S) (n : ¬algebraicRates S)
    (cl : m.algebraicOnEnergy h S) (s : m.Valid r) (e : m.energy r.1 r.2=h)
    (q : k.vec (φ ∘ position) r.1.pair)
    (l : ∀ i, k.rel (φ (rootVar i)) (dist r.1.pair i))
    (p : k.vec u a) (d : k.vec v b)
    {Z : E → E} (z : Law Z) (f : Fibre.Fixes φ Z) (x : Z ∘ (φ ∘ velocity)≠0)
    (B : Basis m (φ.comp sc) Z t (direction φ t) u v) (a0 : a≠0)
    (span : ∃ y g : ℝ, r.2.pair=y • a+g • b) : r∈S := by
  have δ : Delta (φ.comp sc) Z := ⟨z,((Fibre.fixes_iff z).mp f).1⟩
  obtain ⟨α,β,i,j,y⟩ := coordinates δ B (Oval.old w A) x (heldWeight w z f)
  obtain ⟨t',g,o⟩ := span
  obtain ⟨P,Y,G⟩ := freely δ y ((φ.comp sc) g)
  have fixedVec {ι : Type} {v' : ι → E} {b' : ι → ℝ} (r : k.vec v' b')
      (l : Z ∘ v'=0) : (P.comp k).vec v' b' :=
    fun e => ⟨_,Y _ (congrFun l e),r e⟩
  have V : (P.comp k).rel β g := ⟨_,G,k.const g⟩
  refine member w A n cl s e (fixedVec q (funext ((Fibre.fixes_iff z).mp f).2))
    (fun e => ⟨_,Y _ (f _),l e⟩) (fixedVec p B.fixedL)
    ((P.comp k).scale V (fixedVec d B.fixedR)) B.left ?_ ?_ a0 j i o
  · simpa only [zero_smul,add_zero] using combine (a:=β) (b:=0) B.right B.right
  rw [sym,Oval.coeff,sym,B.orth,mul_zero]

end
end Three.Place
