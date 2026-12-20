module

public import Harbor.Radical
public import Harbor.Compact

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r : ℝ→ℝ} {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ→V ℝ}

def step (r : ℝ→ℝ) (t : ℝ) := r t * √(r t) / t
def ray (z : ℝ→V ℝ) (r : ℝ→ℝ) (t : ℝ) := (r t)⁻¹ • z t
def drift (w : ℝ→V ℝ) (r : ℝ→ℝ) (t : ℝ) := √(r t) • w t
def swing (z w : ℝ→V ℝ) (r : ℝ→ℝ) (t : ℝ) := ray z r t ⨯₃ drift w r t

def lock (x₀ x₁ x₂ y₀ y₁ y₂ z w f : ℝ→V ℝ) (r : ℝ→ℝ) (t : ℝ) :=
  lineRule (t⁻¹ • x₀ t) (step r t • x₁ t) (step r t ^ 2 • (t • x₂ t))
    (t⁻¹ • y₀ t) (step r t • y₁ t) (step r t ^ 2 • (t • y₂ t))
    (ray z r t) (drift w r t) (r t ^ 2 • f t)

lemma Exterior.locked [Fintype ι] (p : Exterior m I q v u) (o : ι)
    (a : Survey q x₀ x₁ x₂ X) (b : Survey q y₀ y₁ y₂ Y) (nz : X ⨯₃ Y ≠ 0)
    (d : Arc q z w f) (h : ∀ᶠ t in atTop,0<r t)
    (flat₀ : ∀ᶠ t in atTop,flat (q t)) (rot : ¬ Plane I q) :
    ∀ᶠ t in atTop,lock x₀ x₁ x₂ y₀ y₁ y₂ z w f r t := by
  have s:=a.toArc.normal_smooth b.toArc
  have l:=a.toArc.normal_axis b.toArc flat₀
  have e := p.moving o rot s l ((to_cross a.limit b.limit).eventually_ne nz)
  filter_upwards [e,a.toArc.read s l,b.toArc.read s l,d.read s l,h,eventually_gt_atTop (0:ℝ)]
    with t k x y z h g
  exact observed (Admits.large x (r t * √(r t)) g)
    (Admits.large y (r t * √(r t)) g) (Admits.small z h) (by
      rw [map_smul]
      exact smul_ne_zero (by positivity) k)

lemma opening (a : Survey q x₀ x₁ x₂ X) (b : Survey q y₀ y₁ y₂ Y) (nz : X ⨯₃ Y ≠ 0)
    (h : ∀ᶠ t in atTop,lock x₀ x₁ x₂ y₀ y₁ y₂ z w f r t)
    (i : capped (ray z r)) (j : capped (drift w r)) (k : capped (step r)) (p : 0<c)
    (e : Tendsto (fun t=>r t^2 • f t - (-c) • ray z r t) atTop (𝓝 0)) :
    Tendsto (swing z w r) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨Z,α⟩ := i.limit hl
  obtain ⟨U,β⟩ := j.limit hl
  obtain ⟨d,γ⟩ := k.limit hl
  have ε : Tendsto (fun t=>r t ^2 • f t) (↑l) (𝓝 ((-c) • Z)) := by
    simpa only [sub_add_cancel,zero_add] using
      (e.mono_left hl).add ((tendsto_const_nhds (x:=-c)).smul α)
  have t:=lineRule.limit (a.limit.mono_left hl) (b.limit.mono_left hl) nz
    (γ.smul (a.speed.mono_left hl)) ((γ.pow 2).smul (a.drop.mono_left hl))
    (γ.smul (b.speed.mono_left hl)) ((γ.pow 2).smul (b.drop.mono_left hl))
    α β ε (h.filter_mono hl)
  rw [smul_zero] at t
  have s:=limit_cross α β
  rw [radical nz p t] at s
  exact s

end Harbor
