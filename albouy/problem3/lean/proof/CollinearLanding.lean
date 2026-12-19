import CollinearAdmit

/-! On a fixed order and an allowed directed line, only energy limits the gaps and speeds. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


theorem arrive [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h 0 S φ) (a : Axes t S) (d : Same φ σ)
    (u : m.Persists S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (v : Test m h σ (ray S) r) : r∈S := by
  obtain ⟨L,l,b,e⟩ := gaps w a d u n v.line (dist r.1.pair .x) (dist r.1.pair .y)
  obtain ⟨y,i⟩ := recover v.valid d v.order l b e
  refine landing w a n c v.valid v.energy (k:=L) (p:=fun _ => Place.unit φ .x)
    (d:=fun _ => bearing .x r.1.pair)
    ⟨y,i,fun _ => l,d.multiple a w,?_,?_,?_,v.rate.along t⟩
  · intro Z z f j
    have g : Z ∘ (φ ∘ position)=0 := funext ((Fibre.fixes_iff z).mp f).2
    have p : Z ∘ B .x (φ ∘ position)=0 := by rw [diffB z,g];exact zero_axis .x false
    exact (Place.held z p).2
  · intro f
    have z := normalized φ .x
    change Place.unit φ .x=0 at f
    rw [f,zero_dot] at z
    exact zero_ne_one z
  exact Place.nonzero (base_ne v.valid .x) (Place.positive v.valid .x).ne'

theorem canonical (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (a : Ruler.Straight S)
    (n : ¬algebraicRates S) : ∃ σ, Signed σ ∧ Lines m h S σ (ray S) := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨σ,i,d⟩ := signs w a
  obtain ⟨t,z,_⟩ := Stretch.available s p u (Or.inl a)
  have f := a.fixed s (first_order (fun _ j => (s j).1) u)
  exact ⟨σ,i,fun _ => ⟨member s f w d,arrive w z d u n c⟩⟩

end
end Three.Collinear
