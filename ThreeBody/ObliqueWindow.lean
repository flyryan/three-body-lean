module

public import ThreeBody.ObliqueFlip

/-! # A priori bound on the possible collision window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- No hypothesis on the release angle or on its normalized limit. -/
structure Window {ι : Type*} (L : Filter ι) (p : ι → Track)
    (s lam K Tmax M : ℝ) : Prop where
  strength : 0 < s
  grav : 0 < lam
  bound : 0 < K
  tracks : ∀ᶠ i in L, Law (p i) s ∧ Control (p i) K ∧ (p i).T ≤ Tmax
  thin : Tendsto (fun i => (p i).ε) L (𝓝 0)
  expansion : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Asymmetry (p i) lam M δ

def width (lam M K : ℝ) := 1 + |3*lam*M/2| * 4 * K

lemma Band.close_of_expansion {M : ℝ} (N : Band P s K Tmax)
    (he : Asymmetry P lam M 1) : Close P lam (width lam M K * P.ε) := by
  intro t ht
  have hc := (N.on_circle (Ioo_subset_Ico_self ht)).1
  have hs : |1 - 5*P.C t^2| ≤ 4 := by
    have hh := (sq_le_sq.mpr (hc.trans_eq (abs_one (α := ℝ)).symm))
    rw [abs_le]
    constructor <;> linarith only [hh,sq_nonneg (P.C t)]
  have hj := prod_bound (prod_bound (prod_bound
    (le_refl |3*lam*M/2|) hs) (N.a_bound ht)) (abs_of_pos N.small).le
  have hh := (abs_add_le _ _).trans (add_le_add (he _ ht) hj)
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by unfold width; ring)

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma band : ∀ᶠ i in L, Band (p i) s K Tmax :=
  A.tracks.mono fun _ h => ⟨h.1,h.2.1,A.strength,A.bound,h.2.2⟩

lemma layer {l : Filter ι} (hl : l ≤ L)
    (hv : Tendsto (fun i => (p i).C 0 / (p i).ε) l (𝓝 v)) :
    Layer l p s lam K Tmax M v :=
  ⟨A.strength,A.grav,A.bound,A.tracks.filter_mono hl,A.thin.mono_left hl,hv,
    fun δ hδ => (A.expansion δ hδ).filter_mono hl⟩

lemma exterior :
    ∀ᶠ i in L,
      (width lam M K / lam ≤ (p i).C 0 / (p i).ε →
        0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1) ∧
      ((p i).C 0 / (p i).ε ≤ -(width lam M K / lam) →
        0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1) := by
  filter_upwards [A.band,A.expansion 1 zero_lt_one] with i N hh
  have he := N.small
  have hk := A.bound
  have hp : 0 < width lam M K * (p i).ε := by unfold width; positivity
  have hd := N.close_of_expansion hh
  constructor
  · intro h
    apply N.exterior_positive A.grav hp hd
    rw [div_le_div_iff₀ A.grav he] at h
    rwa [mul_comm lam]
  intro h
  apply N.exterior_negative A.grav hp hd
  have h' : width lam M K / lam ≤ -(p i).C 0 / (p i).ε := by
    rw [neg_div]
    linarith only [h]
  rw [div_le_div_iff₀ A.grav he] at h'
  rwa [mul_comm lam]

end Window

end ThreeBody.Release.Oblique
