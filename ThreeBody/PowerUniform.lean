module

public import ThreeBody.PowerBounds

/-! # One tolerance on moving time intervals -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ : ℝ}

/-- Include zero to make the set nonempty for every formal track. -/
def deviations (P : Track) (s lam : ℝ) : Set ℝ :=
  insert 0 ((fun t => max |P.f t - s| (max |P.g t - 3 * lam| |P.j t|)) '' Ioo 0 P.T)

def tolerance (P : Track) (s lam : ℝ) := sSup (deviations P s lam)

lemma Close.band (h : Close P s lam δ) (hd : 0 ≤ δ) :
    0 ≤ tolerance P s lam ∧ tolerance P s lam ≤ δ ∧
    Close P s lam (tolerance P s lam) := by
  have h0 : (0:ℝ) ∈ deviations P s lam := Or.inl rfl
  have hu : ∀ z ∈ deviations P s lam, z ≤ δ := by
    rintro z (rfl | ⟨t,ht,rfl⟩)
    · exact hd
    simpa only [max_le_iff] using h t ht
  have hb : BddAbove (deviations P s lam) := ⟨δ, fun _ hz => hu _ hz⟩
  refine ⟨le_csSup hb h0,csSup_le ⟨_,h0⟩ hu,?_⟩
  intro t ht
  have he : max |P.f t - s| (max |P.g t - 3 * lam| |P.j t|) ≤ tolerance P s lam :=
    le_csSup hb (Or.inr ⟨t,ht,rfl⟩)
  simpa only [max_le_iff] using he

variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}

/-- Passing an explicit tolerance d is also possible, for example d i = C εᵢ. -/
structure Family (L : Filter ι) (p : ι → Track) (s lam Tmax : ℝ) (d : ι → ℝ) : Prop where
  strength : 0 < s
  grav : 0 < lam
  thin : Tendsto (fun i => (p i).ε) L (𝓝 0)
  tol : Tendsto d L (𝓝 0)
  bounds : ∀ᶠ i in L, Bounds (p i) s lam Tmax (d i)

lemma family_of_close (hs : 0 < s) (hl : 0 < lam)
    (hp : ∀ᶠ i in L, Law (p i) ∧ (p i).T ≤ Tmax)
    (he : Tendsto (fun i => (p i).ε) L (𝓝 0))
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close (p i) s lam δ) :
    Family L p s lam Tmax (fun i => tolerance (p i) s lam) := by
  have hd : Tendsto (fun i => tolerance (p i) s lam) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc (ε/2) (half_pos hε)] with i hi
    have h := hi.band (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
    exact h.2.1.trans_lt (half_lt_self hε)
  refine ⟨hs,hl,he,hd,?_⟩
  have h3 : 0 < 3 * lam := by positivity
  filter_upwards [hp,hc 1 one_pos,hd.eventually (gt_mem_nhds hs),
    hd.eventually (gt_mem_nhds h3)] with i hi h h₁ h₂
  obtain ⟨h₀,hu,hc'⟩ := h.band zero_le_one
  exact ⟨hi.1,hs,hl,hi.2,h₀,hu,h₁,le_of_lt h₂,hc'⟩

end ThreeBody.Release.Power
