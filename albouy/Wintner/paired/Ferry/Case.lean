module

public import Ferry.Impulse

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
structure Case (q : ℝ→Row ι ℝ) (x₀ x₁ x₂ a₀ a₁ a₂ z w g f : ℝ→V ℝ)
    (X A Y C : V ℝ) (c : ℝ) : Prop where
  left : Scope q x₀ x₁ x₂ X A
  right : Scope q a₀ a₁ a₂ Y C
  nz : X ⨯₃ Y≠0
  duo : Duo c z w g f
  law : Parabolic c z w
  record : ∀ᶠ t in atTop, lock x₀ x₁ x₂ a₀ a₁ a₂ z w g (radius z) t

def diff (x₀ x₁ a₀ a₁ z w : ℝ→V ℝ) (t : ℝ) :=
  remnant (scaled x₀ t) (x₁ t) (scaled a₀ t) (a₁ t)
    (ray z (radius z) t) (drift w (radius z) t) (step (radius z) t)

def output (X A Y C Z D : V ℝ) (a c : ℝ) :=
  (c*a) • (Z ⨯₃ fit X Y Z A C) - D ⨯₃ (-((3*a) • fit X Y D A C))

def lead (c : ℝ) := 3/2*√(2*c)
lemma lead_pos (p : 0<c) : 0 < lead c := by unfold lead; positivity

variable (s : Case q x₀ x₁ x₂ a₀ a₁ a₂ z w g f X A Y C c)
include s

lemma Case.annihilates {l : Filter ℝ} [l.NeBot] (h : l ≤ atTop)
    (k : Tendsto (ray z (radius z)) l (𝓝 Z)) : (X ⨯₃ Y) ⬝ᵥ Z=0 := by
  have e:=limit_cross (s.left.limit.mono_left h) (s.right.limit.mono_left h)
  exact tendsto_nhds_unique_of_eventuallyEq (limit_dot e k) tendsto_const_nhds
    ((s.record.filter_mono h).mono fun _ r=>r.1)

lemma Case.asymptotic {l : Filter ℝ} [l.NeBot] (h : l ≤ atTop)
    (hz : Tendsto (ray z (radius z)) l (𝓝 Z))
    (hw : Tendsto (drift w (radius z)) l (𝓝 U)) :
    Tendsto (impulse z w c) l (𝓝 (output X A Y C Z (U-lead c • Z) (lead c) c)) := by
  have x:=s.left.limit.mono_left h
  have y:=s.right.limit.mono_left h
  have a:=s.left.change.mono_left h
  have b:=s.right.change.mono_left h
  have d:=(scale_step s.duo s.law).mono_left h
  have e:=lim_remnant x y s.nz (s.annihilates h hz) (s.left.speed.mono_left h)
    (s.right.speed.mono_left h) hz hw d
  have k:=lim_rem x y s.nz hz a b (s.left.less.mono_left h) (s.right.less.mono_left h)
    e d ((vanish_tide s.duo s.law).mono_left h)
  have j:=(d.const_mul c).smul (limit_cross hz (limit_fit x y s.nz hz a b))
  refine (j.sub (limit_cross e k)).congr' ?_
  filter_upwards [s.record.filter_mono h,(limit_cross x y).eventually_ne s.nz] with t r o
  exact (units o r (zoom t) c).symm

lemma Case.raw : Tendsto (momentum z w) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l h
  obtain ⟨_,k⟩:=s.duo.north.limit h
  obtain ⟨_,a⟩:=s.duo.runner.limit h
  exact vanish s.duo h (s.asymptotic h k a)

end Ferry
