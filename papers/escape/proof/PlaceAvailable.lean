import PlaceChoose

/-! A position specialization that also carries a velocity basis transfers membership. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  [LinearOrder E] [IsStrictOrderedRing E] {u v : Idx → E} {a b : Idx → ℝ} {x : E} {y : ℝ}


theorem available (w : Ruler.At m h ℓ S φ) (A : Axes t S) (n : ¬algebraicRates S)
    (cl : m.algebraicOnEnergy h S) (s : m.Valid r) (e : m.energy r.1 r.2=h)
    (q : k.vec (φ ∘ position) r.1.pair)
    (l : ∀ i, k.rel (φ (rootVar i)) (dist r.1.pair i))
    (p : k.vec u a) (d : k.vec v b)
    (i : Along t (direction φ t) u) (j : Along t (direction φ t) v)
    (fix : ∀ Z : E → E, Law Z → Fibre.Fixes φ Z → Z ∘ u=0 ∧ Z ∘ v=0)
    (a0 : a≠0) (ind : ∀ x : E, v≠x • u)
    (span : ∃ y g : ℝ, r.2.pair=y • a+g • b) : r∈S := by
  obtain ⟨Z,z,f,x⟩ := Jacobi.vertical w.valid w.kernel n
  have x' : Z ∘ (φ ∘ velocity)≠0 := fun h => x (congrFun h)
  have δ : Delta (φ.comp sc) Z := ⟨z,((Fibre.fixes_iff z).mp f).1⟩
  have u0 : u≠0 := fun u' => a0 (funext fun b => k.vanish (p b) (congrFun u' b))
  obtain ⟨l₁,l₂⟩ := fix _ z f
  exact viaBasis w A n cl s e q l p (k.mapOrtho m p d a0) z f x'
    (adjust m δ i j l₁ l₂ u0 ind) a0 (sameSpan _ _ span)

end
end Three.Place
