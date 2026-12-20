module

public import Drive.Sweep

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

variable {R:ℝ→ℝ}

lemma Turn.only (g:Turn R ε a b t) (h:s∈Icc a b) (k:deriv R s=0):s=t:=by
  rcases lt_trichotomy s t with m|e|m
  · have i:=g.before s ⟨h.1,m⟩
    simp [k] at i
  · exact e
  have i:=g.after s ⟨m,h.2⟩
  simp [k] at i

lemma Turn.strict (g:Turn R ε a b t) (h:s∈Icc a b) (m:s≠t):ε*R s<ε*R t:=by
  rcases m.lt_or_gt with i|i
  · exact g.rise ⟨h.1,i.le⟩ (right_mem_Icc.mpr g.inside.1.le) i
  exact g.fall (left_mem_Icc.mpr g.inside.2.le) ⟨i.le,h.2⟩ i

private lemma right_near (g:Turn R ε a b t) (e:∀ᶠ s in 𝓝 t,ε*R t≤ε*R s):False:=by
  obtain ⟨s,h,m⟩:=((e.filter_mono (nhdsWithin_le_nhds (s:=Ioi t))).and
    (eventually_of_mem (Ioo_mem_nhdsGT g.inside.2) (fun _ h=>h))).exists
  exact h.not_gt (g.strict ⟨g.inside.1.le.trans m.1.le,m.2.le⟩ m.1.ne')

lemma Turn.upper (g:Turn R 1 a b t):
    IsLocalMax R t ∧ ¬ IsLocalMin R t :=by
  constructor
  · change ∀ᶠ s in 𝓝 t,R s≤R t
    filter_upwards [Icc_mem_nhds g.inside.1 g.inside.2] with s hs
    rcases eq_or_ne s t with h|h
    · rw [h]
    simpa using (g.strict hs h).le
  intro v
  apply right_near g
  simpa using (show ∀ᶠ s in 𝓝 t,R t≤R s from v)

lemma Turn.lower (g:Turn R (-1) a b t):
    IsLocalMin R t ∧ ¬ IsLocalMax R t :=by
  constructor
  · change ∀ᶠ s in 𝓝 t,R t≤R s
    filter_upwards [Icc_mem_nhds g.inside.1 g.inside.2] with s hs
    rcases eq_or_ne s t with h|h
    · rw [h]
    simpa using (g.strict hs h).le
  intro v
  apply right_near g
  simpa using (show ∀ᶠ s in 𝓝 t,R s≤R t from v)

end Drive
