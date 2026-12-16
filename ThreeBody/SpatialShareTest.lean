module

public import ThreeBody.SpatialSharePairs

/-! # A necessary and sufficient test for any monotone measuring device -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

variable {E : Type*} [LinearOrder E] {f : ℚ → E}

def Works (f : ℚ → E) :=
  ∃ F : E → ℕ, ∀ {s b c}, Pair s b c → Tally b c (F (f s))

def Separates (f : ℚ → E) :=
  f west.left<f west.right ∧ f east.left<f east.right

def read (f : ℚ → E) (u : E) : ℕ :=
  if u≤f west.left then 3 else if u≤f east.left then 2 else 0

lemma correct (hf : Monotone f) (ht : Separates f) (h : Pair s b c) :
    Tally b c (read f (f s)) := by
  obtain ⟨hw,he⟩ := outside h.den
  have h₁ : f s≤f west.left ↔ s≤west.left :=
    ⟨fun t => hw.resolve_right fun z => ht.1.not_ge ((hf z).trans t),fun t => hf t⟩
  have h₂ : f s≤f east.left ↔ s≤east.left :=
    ⟨fun t => he.resolve_right fun z => ht.2.not_ge ((hf z).trans t),fun t => hf t⟩
  rw [h.answer,read,count]
  simp only [h₁,h₂]

omit [LinearOrder E] in
lemma distinct (hk : Works f) (hs : ∃ b c, Pair s b c) (hp : ∃ b c, Pair p b c)
    (hn : count s≠count p) : f s≠f p := by
  obtain ⟨F,hF⟩ := hk
  obtain ⟨b,c,h⟩ := hs
  obtain ⟨b',c',h'⟩ := hp
  intro he
  apply hn
  exact (h.answer.mp (hF h)).trans ((congrArg F he).trans (h'.answer.mp (hF h')).symm)

theorem criterion (hf : Monotone f) : Works f ↔ Separates f := by
  obtain ⟨ha,hb,hc,hd⟩ := four
  obtain ⟨hl,hr,hu,hv⟩ := distinguish
  constructor
  · intro hk
    exact ⟨(hf west_unit.ordered.le).lt_of_ne (distinct hk ha hb (by omega)),
      (hf east_unit.ordered.le).lt_of_ne (distinct hk hc hd (by omega))⟩
  exact fun ht => ⟨read f,fun h => correct hf ht h⟩

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
