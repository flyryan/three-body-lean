module

public import ThreeBody.SpatialWitness

/-! # A shared physical trace identifies every admissible lift -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

lemma Seen.data₁ (H : Seen M e f t z) (G : Law M e f g t) (hz : r₁ (z 0) = 0) :
    (vel M (z 0)).2.2 = deriv (fun u => (f u).2.2) t ∧
    Tendsto (fun s => unitEdge ((f s).2.1 - (f s).1)) (𝓝[≠] t) (𝓝 (ray (z 0).2.1)) := by
  obtain ⟨h,d,hd⟩ := G.first (by rw [←H.agrees G.cont,(H.run.valid 0).equal₁]; exact hz)
  have hs := (H.run.spectator₁ hz).1
  have hr := H.run.direction₁ hz
  rw [clock_zero] at hs hr
  have he := H.direction (i := fun Q => Q.2.1 - Q.1) hr hd
  rw [he]
  exact ⟨H.third (i := fun Q => Q.2.2) hs h,hd⟩

lemma Seen.data₂ (H : Seen M e f t z) (G : Law M e f g t) (hz : r₂ (z 0) = 0) :
    (vel M (z 0)).1 = deriv (fun u => (f u).1) t ∧
    Tendsto (fun s => unitEdge ((f s).2.2 - (f s).2.1)) (𝓝[≠] t) (𝓝 (ray (z 0).2.2.1)) := by
  obtain ⟨h,d,hd⟩ := G.second (by rw [←H.agrees G.cont,(H.run.valid 0).equal₂]; exact hz)
  have hs := (H.run.spectator₂ hz).1
  have hr := H.run.direction₂ hz
  rw [clock_zero] at hs hr
  have he := H.direction (i := fun Q => Q.2.2 - Q.2.1) hr hd
  rw [he]
  exact ⟨H.third (i := fun Q => Q.1) hs h,hd⟩

lemma Seen.data₃ (H : Seen M e f t z) (G : Law M e f g t) (hz : r₃ (z 0) = 0) :
    (vel M (z 0)).2.1 = deriv (fun u => (f u).2.1) t ∧
    Tendsto (fun s => unitEdge ((f s).1 - (f s).2.2)) (𝓝[≠] t) (𝓝 (ray (z 0).2.2.2)) := by
  obtain ⟨h,d,hd⟩ := G.last (by rw [←H.agrees G.cont,(H.run.valid 0).equal₃]; exact hz)
  have hs := (H.run.spectator₃ hz).1
  have hr := H.run.direction₃ hz
  rw [clock_zero] at hs hr
  have he := H.direction (i := fun Q => Q.1 - Q.2.2) hr hd
  rw [he]
  exact ⟨H.third (i := fun Q => Q.2.1) hs h,hd⟩

theorem Seen.unique (H : Seen M e f t z) (W : Seen M e f t w) (G : Law M e f g t) :
    Match M e z w := by
  have hx := (H.agrees G.cont).trans (W.agrees G.cont).symm
  have I := H.run.valid 0
  have J := W.run.valid 0
  have hp := (H.run.full 0).1
  rcases (vol_nonneg (z 0)).eq_or_lt with hv|hv
  · obtain ⟨h₁,h₂,h₃⟩ := I.same_radii J hx
    apply H.run.related W.run
    rcases I.binary hp hv.symm with h|h|h
    · have hz := (r₁_eq _).mpr h.1
      have h₀ := H.data₁ G hz
      have h' := W.data₁ G (h₁.symm.trans hz)
      exact I.contact₁_turns J hp hz hx (h₀.1.trans h'.1.symm)
        (tendsto_nhds_unique h₀.2 h'.2)
    · have hz := (r₂_eq _).mpr h.1
      have h₀ := H.data₂ G hz
      have h' := W.data₂ G (h₂.symm.trans hz)
      exact I.contact₂_turns J hp hz hx (h₀.1.trans h'.1.symm)
        (tendsto_nhds_unique h₀.2 h'.2)
    · have hz := (r₃_eq _).mpr h.1
      have h₀ := H.data₃ G hz
      have h' := W.data₃ G (h₃.symm.trans hz)
      exact I.contact₃_turns J hp hz hx (h₀.1.trans h'.1.symm)
        (tendsto_nhds_unique h₀.2 h'.2)
  have hc : Sundman.ordinary (f t) := by rw [←H.agrees G.cont,I.ordinary]; exact hv
  exact H.run.determined W.run hv hx
    ((H.ordinary_velocity G hc).trans (W.ordinary_velocity G hc).symm)

end ThreeBody.Space
