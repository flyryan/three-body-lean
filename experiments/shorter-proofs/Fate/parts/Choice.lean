/-!
## Following the short side

If a triangle has diameter greater than twice the cutoff u,
at most one side can have length ≤ u. If some side is always shorter
than u, continuity therefore fixes its label even when u varies.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail.Run

def Along (x y : Run) := y = x ∨ y = x.rot ∨ y = x.rot.rot
def Short (x : Run) (t u : ℝ) := x.r t < u ∨ x.rot.r t < u ∨ x.rot.rot.r t < u

variable {x : Run} {u : ℝ → ℝ} {b t : ℝ}

lemma Short.turn (h : Short x t b) : Short x.rot t b :=
  h.elim (fun a => .inr (.inr a)) (Or.imp_right Or.inl)

lemma Short.avoid (h : Short x t b) (l : 2*b < x.span t) : x.r t ≠ b := by
  intro e
  rcases h with a|a|a
  · exact a.ne e
  · linarith only [e,l,a,x.triangle t]
  · have h := x.rot.rot.triangle t
    rw [perm,perm] at h
    change x.span t ≤ x.rot.rot.r t + x.r t at h
    linarith only [e,l,a,h]

lemma stay (h : Continuous u) {T : ℝ} (g : ∀ t ≥ T, 0 ≤ t ∧ 2*u t < x.span t ∧ Short x t (u t))
    (h₀ : x.r T < u T) : ∀ᶠ t in atTop, x.r t < u t := by
  filter_upwards [eventually_ge_atTop T] with t ht
  by_contra! e
  have hc : ContinuousOn (fun s => x.r s-u s) (Icc T t) :=
    fun s hs => ((x.cont (g s hs.1).1).sub h.continuousAt).continuousWithinAt
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht hc
    (show (0:ℝ) ∈ Icc (x.r T-u T) (x.r t-u t) from ⟨sub_nonpos.mpr h₀.le,sub_nonneg.mpr e⟩)
  obtain ⟨_,l,k⟩ := g s hs.1
  exact k.avoid l (sub_eq_zero.mp eq)

theorem select (h : Continuous u) (size : ∀ᶠ t in atTop, 2*u t < x.span t)
    (small : ∀ᶠ t in atTop, Short x t (u t)) :
    ∃ y, Along x y ∧ ∀ᶠ t in atTop, y.r t < u t := by
  obtain ⟨T,g⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and (size.and small))
  have turn (z : Run) (a : ∀ t ≥ T, 0 ≤ t ∧ 2*u t < z.span t ∧ Short z t (u t)) :
      ∀ t ≥ T, 0 ≤ t ∧ 2*u t < z.rot.span t ∧ Short z.rot t (u t) := by
    intro t ht
    rw [perm]
    exact ⟨(a t ht).1,(a t ht).2.1,(a t ht).2.2.turn⟩
  rcases (g T le_rfl).2.2 with hx|hy|hz
  · exact ⟨x,.inl rfl,stay h g hx⟩
  · exact ⟨x.rot,.inr (.inl rfl),stay h (turn x g) hy⟩
  · exact ⟨x.rot.rot,.inr (.inr rfl),stay h (turn x.rot (turn x g)) hz⟩

end ThreeBody.Space.Tail.Run
end
end
