import PlaceLength

/-! What the independent changes of length carry to an arbitrary proposed physical state. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}
  [LinearOrder E] [IsStrictOrderedRing E]


def spanArm (φ : Phase →+* E) (t : Edge) := 2*φ (rootVar (Axial.left t))

structure Arrival (φ : Phase →+* E) (t : Edge) (r : Snapshot)
    (k : Link (φ.comp sc) (RingHom.id ℝ)) (P : V E) (T : V ℝ) : Prop where
  q : k.vec (φ ∘ position) r.1.pair
  l : ∀ i, k.rel (φ (rootVar i)) (dist r.1.pair i)
  e : k.vec (unit φ t) (bearing t r.1.pair)
  link : k.vec P T
  side : ∃ x : E, P=x • Axial.H t (φ ∘ position)
  nz : P≠0
  fixed : stationary (φ.comp sc) (φ (rootVar t)) (spanArm φ t) (Axial.H t (φ ∘ position)) P

lemma travel (w : Ruler.At m h 0 S φ) (a : Axes t S) (u : m.Persists S)
    (n : ¬algebraicRates S) (l : Match m t S) (s : m.Valid r)
    (e : dist r.1.pair (Axial.left t)=dist r.1.pair (Axial.right t))
    (o : admits t S (bearing t r.1.pair) T)
    (v : ∃ x : ℝ, Axial.H t r.1.pair=x • T) :
    ∃ (K : Link (φ.comp sc) (RingHom.id ℝ)) (P : V E), Arrival φ t r K P T := by
  obtain ⟨K,b,i⟩ := admitted w o
  obtain ⟨_,_,d,f,d₁,d₂,f₁,f₂⟩ := (a.moves w u n).split
  obtain ⟨L,x,y,z⟩ := orient d (base2 φ t) (radius φ t) d₁ d₂ b i (dist r.1.pair t)
  obtain ⟨c,eq⟩ := v
  have j := held f.law f₁
  have g := model w l (a.witness.imp fun _ h => h.1)
  have g' := actual s e
  obtain ⟨M,P,base,bearing',alt,A,B',C,D⟩ := align g f j.1 f₂ j.2 (high w a) x y z
    ((dist r.1.pair t+2*dist r.1.pair (Axial.left t))⁻¹*c)
  rw [←smul_smul,←eq] at alt
  change M.vec _ (normed (Axial.H t r.1.pair)
    (dist r.1.pair t+2*dist r.1.pair (Axial.left t))) at alt
  have h := g.newArm g' base alt
  refine ⟨M,P,M.columns t ?_ ?_,lengths w l base h e,bearing',A,B',C,D⟩
  · have y' := M.scale base bearing'
    rwa [unit,bearing,unnorm _ g.base,unnorm _ g'.base] at y'
  have y' := M.scale (M.plus base h) alt
  rwa [unnorm _ g.sum,unnorm _ g'.sum] at y'

end
end Three.Place
