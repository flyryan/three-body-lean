/-! ## Sharpness among motions that stay separated for all time -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Sides.Scatter
open Turn (Rates Feasible)

variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- Fix the actual positions, the three feasible radial rates and any
d below half the original minimum distance. Even within motions whose
three distances exceed d(1+|t|) at every real t, one fewer derivative
does not suffice to recover the three distance functions. -/
theorem separated (hr : Feasible P r) {d : ℝ} (hd : 0 < d) (hi : 2*d < gap P) :
    ∃ V W f g, MaximalFlight M P V univ f ∧ MaximalFlight M P W univ g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      (∀ t, d*(1+|t|) < gap (f t)) ∧ (∀ t, d*(1+|t|) < gap (g t)) ∧
      Observations (order P r - 1) f g ∧ ¬ History univ univ f g := by
  by_cases hc : Collinear P
  · obtain ⟨V,W,h,k,v,w,e⟩ := flat M hd hi hc hr
    obtain ⟨f,H,hf⟩ := h.motion
    obtain ⟨g,K,hg⟩ := k.motion
    refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,fun a => e ((inputs H K hp hp).mpr a).1⟩
    rw [order,ite_eq_left hc]
    exact same_first H K hp (v.trans w.symm)
  obtain ⟨V,W,h,k,v,w,e,j,u⟩ := triangular M hd hi hc r
  obtain ⟨f,H,hf⟩ := h.motion
  obtain ⟨g,K,hg⟩ := k.motion
  refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,?_⟩
  · rw [←v]
    exact until_last hc H K hp e
  exact fun a => ((inputs H K hp hp).mpr a).2.elim j u

theorem rivals (hr : Feasible P r) :
    ∃ V W D F f g, MaximalFlight M P V D f ∧ MaximalFlight M P W F g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      Observations (order P r - 1) f g ∧ ¬ History D F f g := by
  have h := (positive _).mpr hp
  obtain ⟨V,W,f,g,H,K,v,w,_,_,eq,ne⟩ :=
    separated M hp hr (d := gap P/3) (by linarith) (by linarith)
  exact ⟨V,W,univ,univ,f,g,H,K,v,w,eq,ne⟩

theorem possible : (∃ V D f, MaximalFlight M P V D f ∧ Turn.rates P V = r) ↔ Feasible P r := by
  constructor
  · rintro ⟨V,_,_,_,rfl⟩
    exact Turn.necessary P V
  intro hr
  obtain ⟨V,_,D,_,f,_,H,_,v,_⟩ := rivals M hp hr
  exact ⟨V,D,f,H,v⟩

theorem minimum (hr : Feasible P r) :
    IsLeast {n | Determines M P r n} (order P r) := by
  constructor
  · intro V Q W D F f g H K hq h
    rw [←h]
    exact (enough H K hp hq).mp
  intro n (hn : Determines M P r n)
  obtain ⟨_,_,_,_,_,_,H,K,v,_,eq,miss⟩ := rivals M hp hr
  by_contra! e
  exact miss (hn H K hp v fun i hi => eq i (by omega))

end ThreeBody.Space.Sides.Scatter
end
end
