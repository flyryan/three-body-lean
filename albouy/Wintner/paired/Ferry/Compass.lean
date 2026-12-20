module

public import Ferry.Frames

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma velocity_limit (p : Duo c z w g f) (s : Parabolic c z w)
    (e : Tendsto (direction z) atTop (𝓝 Z)) :
    Tendsto (drift w (radius z)) atTop (𝓝 (√(2*c) • Z)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l h
  obtain ⟨U,k⟩:=p.runner.limit h
  rw [←coasting h p s (e.mono_left h) k]
  exact k

variable [Fintype ι]

/-- For every noncollinear outer triangle the linear map determined by
the two differential accelerations preserves the line of separation. -/
def Compatible (m : ι→ℝ) (u : Row ι ℝ) (Z : V ℝ) : Prop :=
  ∀ o l k, (u l-u o) ⨯₃ (u k-u o)≠0 →
    ((u l-u o) ⨯₃ (u k-u o)) ⬝ᵥ Z=0 ∧
    Z ⨯₃ fit (u l-u o) (u k-u o) Z
      (force m u l-force m u o) (force m u k-force m u o)=0

structure Compass (c : ℝ) (z w : ℝ→V ℝ) (Z A : V ℝ) : Prop extends Parabolic c z w where
  unit : Z ⬝ᵥ Z=1
  bearing : Tendsto (direction z) atTop (𝓝 Z)
  velocity_vector : Tendsto (drift w (radius z)) atTop (𝓝 (√(2*c) • Z))
  spin : Tendsto (momentum z w) atTop (𝓝 0)
  impulse : Tendsto (unit_turn z w) atTop (𝓝 (late_spin c Z A))
  bend : Tendsto (fun t=>t • (direction z t-Z)) atTop (𝓝 (offset Z A))

theorem pair_result (a : Pair u i j) (p : Exterior m I q v u)
    (s : ∀ᶠ t in atTop,flat (q t)) (g : ¬Plane I q) (h : triangle u) :
    ∃ Z, Compass (m i+m j) (Harbor.edge q i j) (Harbor.edge v i j) Z (field m u i Z)
      ∧ Compatible m u Z := by
  obtain ⟨o,l,k,b⟩:=h
  have r:=capture a p s g b
  obtain ⟨Z,e⟩:=bearing r.duo r.law r.raw
  have df:=vector a p r.law e
  exact ⟨Z,⟨r.law,unit_axis (le_refl _) r.duo.pos e,e,velocity_limit r.duo r.law e,r.raw,
    spin_limit r.duo r.law e df r.raw, position_limit r.duo r.law e df r.raw⟩,
    fun _ _ _ h=>(capture a p s g h).align e⟩

end Ferry
