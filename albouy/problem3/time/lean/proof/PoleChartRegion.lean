import PoleChartAccess

/-! The open physical region in the outgoing chart. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


/-- The sign of the square root selects the outgoing sheet. -/
structure Good (w : Space) : Prop where
  access : w.2 ∈ p.O
  plus : p.leg p.β w ≠ 0
  minus : p.leg (-p.α) w ≠ 0
  root : 0 < p.speedSq w

def U₀ := interior {w : Space | p.Good w}

structure Legal (w : Space) : Prop where
  inside : w ∈ p.U₀
  sign : 0 < w.1

variable {p} {z : State} {w : Space}

lemma region (k : z ∈ p.O) : (0,z) ∈ p.U₀ := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  have l (b : ℝ) : ∀ᶠ w in 𝓝 ((0:ℝ),z), p.leg b w ≠ 0 :=
    ((p.legs b).analytic k).continuousAt.eventually_ne (by rw [leg0];exact k.2.1)
  filter_upwards [continuousAt_snd (p.isOpen.mem_nhds k),l p.β,l (-p.α),
    (p.square.analytic k).continuousAt.eventually (lt_mem_nhds (speedPos k))]
    with y a b c t using ⟨a,b,c,t⟩

theorem legal_open (a : p.Legal w) : ∀ᶠ u in 𝓝 w, p.Legal u := by
  filter_upwards [isOpen_interior.mem_nhds a.inside,continuousAt_fst (lt_mem_nhds a.sign)]
    with _ h i using ⟨h,i⟩

theorem near (k : z ∈ p.O) :
    ∀ᶠ w in 𝓝 ((0:ℝ),z), 0 < w.1 → p.Legal w := by
  filter_upwards [isOpen_interior.mem_nhds (region k)] with _ j e using ⟨j,e⟩

lemma Legal.good (a : p.Legal w) : p.Good w := interior_subset a.inside
lemma Legal.base (a : p.Legal w) : w.2 ∈ p.O := a.good.access
lemma Legal.coeff (a : p.Legal w) : 0 < p.a w := Real.sqrt_pos.2 a.good.root

end Site

end
end Three.PoleChart
