module

public import ThreeBody.SpaceNewtonEventDip

/-! # The interval between two certified gates contains a whole connected component. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

variable {a c : ℝ} (hp : Pass F s z p t)

lemma close_unsafe (hx : x ∈ CloseTimes F a c) (hf : Safe F x) : False := by
  obtain ⟨_,p,hp⟩ := hx
  exact hp.not_ge (hf p)

lemma close_times_mono (hl : a ≤ s) (hr : z ≤ c) :
    CloseTimes F s z ⊆ CloseTimes F a c :=
  fun _ hx => ⟨Ioo_subset_Ioo hl hr hx.1,hx.2⟩

include hp

theorem Pass.component (hl : a ≤ s) (hr : z ≤ c) :
    connectedComponentIn (CloseTimes F a c) t = CloseTimes F s z := by
  have hsub := close_times_mono (F := F) hl hr
  apply Subset.antisymm _ (hp.interval.subset_connectedComponentIn hp.member hsub)
  intro x hx
  have hmem := mem_connectedComponentIn (hsub hp.member)
  have hc := isPreconnected_connectedComponentIn (x := t) (F := CloseTimes F a c)
  have hs := connectedComponentIn_subset (CloseTimes F a c) t
  refine ⟨⟨?_,?_⟩,(hs hx).2⟩
  · by_contra! h
    exact close_unsafe (hs (hc.ordConnected.out hx hmem ⟨h,hp.here.1.le⟩)) hp.left
  by_contra! h
  exact close_unsafe (hs (hc.ordConnected.out hmem hx ⟨hp.here.2.le,h⟩)) hp.right

lemma Pass.connected (hl : a ≤ s) (hr : z ≤ c)
    (hx : x ∈ CloseTimes F s z) :
    connectedComponentIn (CloseTimes F a c) x =
      connectedComponentIn (CloseTimes F a c) t :=
  (connectedComponentIn_eq (show x ∈ connectedComponentIn (CloseTimes F a c) t by
    rwa [hp.component hl hr])).symm

theorem Pass.exclusive (hl : a ≤ s) (hr : z ≤ c) :
    ∀ x ∈ connectedComponentIn (CloseTimes F a c) t, ∀ q,
      distance F q x < 3/5 ↔ q = p := by
  rw [hp.component hl hr]
  intro x hx q
  exact ⟨hp.same hx.1,fun h => h.symm ▸ hp.gap hx⟩

theorem Pass.strict (hx : x ∈ Icc s z) (hne : x ≠ t) :
    distance F p t < distance F p x := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hp.here.1.trans hp.here.2).le) (hp.cont p)
  have hnt : t ∈ Icc s z := ⟨hp.here.1.le,hp.here.2.le⟩
  have huniq : ∀ y ∈ Icc s z, IsMinOn (distance F p) (Icc s z) y → y = t := by
    intro y hy hh
    have hd := (hh hnt).trans_lt hp.min.1
    have hl : s < y := lt_of_le_of_ne hy.1 (fun e => (hd.trans_le (hp.left p)).ne (by rw [e]))
    have hr : y < z := lt_of_le_of_ne hy.2 (fun e => (hd.trans_le (hp.right p)).ne (by rw [e]))
    exact (hp.only y ⟨hl,hr⟩ p ⟨hd,hh.isLocalMin (Icc_mem_nhds hl hr)⟩).2
  have he := huniq u hu hm
  subst u
  exact lt_of_not_ge (fun h => hne (huniq x hx (fun _ hw => h.trans (hm hw))))

end Newton

end ThreeBody.Space
