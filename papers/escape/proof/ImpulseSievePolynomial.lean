import ImpulseSieveRank

/-! Nonzero polynomial witnesses combine in the real generic filter. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
open MvPolynomial
variable {Q W : Point → Point} {e f : Edge} {n x y a b : Point → V ℝ}

def CoordinateInput (Q : Point → Point) :=
  ∀ e, ∃ c : V (Poly ℝ), ∀ v, eval v ∘ c = edgeAt (Q v) e

lemma CoordinateInput.vary : CoordinateInput id :=
  fun e => ⟨RealPhase.coords e,fun _ => rfl⟩

lemma CoordinateInput.fixed (q : Point) : CoordinateInput (fun _ => q) := by
  intro e
  exact ⟨C ∘ edgeAt q e,fun v => by ext i; simp⟩

lemma CoordinateInput.pole (h : CoordinateInput W) :
    ∃ c : V (Poly ℝ), ∀ v, eval v ∘ c = ImpulseSieve.pole (W v) := by
  obtain ⟨i,hi⟩ := h .x
  obtain ⟨j,hj⟩ := h .y
  refine ⟨i ×₃ j,fun v => ?_⟩
  rw [map_cross,hi,hj]
  rfl

lemma common {s : Point → ℝ} (p : Poly ℝ) (r : ∀ v, eval v p = s v)
    (w : ∃ v, s v ≠ 0) : ∀ᶠ v in RealPhase.generic, s v ≠ 0 := by
  refine ⟨p,?_,fun v h => ?_⟩
  · obtain ⟨v,h⟩ := w
    intro he
    exact h (by rw [← r,he,map_zero])
  · change s v ≠ 0
    rwa [← r v]

lemma frequent_area (a : CoordinateInput Q) (b : CoordinateInput W)
    (h : ∃ v, area (Q v) (W v) e ≠ 0) :
    ∀ᶠ v in RealPhase.generic, area (Q v) (W v) e ≠ 0 := by
  obtain ⟨n,hn⟩ := b.pole
  obtain ⟨z,hz⟩ := a e
  refine common (n ⋆₃ z) (fun v => ?_) h
  rw [map_dot,hn,hz]; rfl

lemma frequent_speed (b : CoordinateInput W)
    (h : ∃ v, speed (W v) e ≠ speed (W v) f) :
    ∀ᶠ v in RealPhase.generic, speed (W v) e ≠ speed (W v) f := by
  obtain ⟨x,hx⟩ := b e
  obtain ⟨y,hy⟩ := b f
  obtain ⟨z,hz⟩ := h
  have w : ∃ t, speed (W t) e - speed (W t) f ≠ 0 := ⟨z,sub_ne_zero.mpr hz⟩
  apply Eventually.mono (p:=fun v => speed (W v) e - speed (W v) f ≠ 0) _ (fun _ => sub_ne_zero.mp)
  refine common ((x ⋆₃ x) - (y ⋆₃ y)) (fun v => ?_) w
  rw [map_sub,map_dot,map_dot,hx,hy]; rfl

lemma frequent_gap (a : CoordinateInput Q) (b : CoordinateInput W)
    (h : ∃ v, gap (Q v) (W v) e f ≠ 0) :
    ∀ᶠ v in RealPhase.generic, gap (Q v) (W v) e f ≠ 0 := by
  obtain ⟨n,hn⟩ := b.pole
  obtain ⟨x,hx⟩ := b e
  obtain ⟨y,hy⟩ := b f
  obtain ⟨i,hi⟩ := a e
  obtain ⟨j,hj⟩ := a f
  refine common (((n ×₃ x) ⋆₃ i)^2 * ((y ⋆₃ y)*(n ⋆₃ j)^2) -
    ((n ×₃ y) ⋆₃ j)^2 * ((x ⋆₃ x)*(n ⋆₃ i)^2)) (fun v => ?_) h
  simp only [map_sub,map_mul,map_pow,map_dot,map_cross,hx,hy,hn,hi,hj]
  rfl

end
end Three.ImpulseSieve
