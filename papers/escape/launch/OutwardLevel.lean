import OutwardLimit
import CycleOutcomeCriterion

/-! From strict inequalities at launch to the full spatial level.
The inputs are consecutive gaps and rates, so centering is automatic. -/
namespace Three.Outward
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology ImpulseSieve

structure Test (m : Data) (q v : Point) (d a : ℝ) : Prop where
  start : Start m q v d a
  box : Margins v a
  spatial : pole q ⋆₃ edgeAt v .y ≠ 0
  scalene : ∀ e, speed q (Axial.left e) ≠ speed q (Axial.right e)

variable {m : Data} {q v : Point} {d a : ℝ} {I : Set ℝ} {p w : ℝ → Triple}

def level (m : Data) (q v : Point) :=
  m.shell (m.energy (m.body q) (m.body v)) (m.angular (m.body q) (m.body v))

lemma Test.onLevel (h : Test m q v d a) : (m.body q,m.body v) ∈ level m q v := by
  refine ⟨⟨?_,m.body_centered _,m.body_centered _⟩,rfl,rfl⟩
  rw [← Triple.admissible,m.body_pair]
  exact h.start.regular

private lemma normal (x y z n : V ℝ) (a : x ⋆₃ n = 0) (b : y ⋆₃ n = 0)
    (c : z ⋆₃ n = 0) (d : (x ×₃ y) ⋆₃ z ≠ 0) : n = 0 := by
  funext i
  apply (mul_eq_zero.mp (show ((x ×₃ y) ⋆₃ z) * n i = 0 from ?_)).resolve_left d
  calc
    _ = (y ×₃ z) i * (x ⋆₃ n) + (z ×₃ x) i * (y ⋆₃ n) + (x ×₃ y) i * (z ⋆₃ n) := by
      fin_cases i <;> simp [dot3,cross] <;> ring
    _ = 0 := by rw [a,b,c]; ring

lemma Test.outside (h : Test m q v d a) : ExitSpatial.outside (m.body q,m.body v) := by
  rintro n ne ⟨x,y,_,z⟩
  apply ne
  apply normal _ _ _ _ _ _ _ h.spatial
  · simpa only [m.body_pair] using (show edgeAt (m.body q).pair .x ⋆₃ n = 0 by
      rw [Triple.ex]; exact x)
  · simpa only [m.body_pair] using (show edgeAt (m.body q).pair .y ⋆₃ n = 0 by
      rw [Triple.ey]; exact y)
  · simpa only [m.body_pair] using (show edgeAt (m.body v).pair .y ⋆₃ n = 0 by
      rw [Triple.ey]; exact z)

lemma Test.unequal (h : Test m q v d a) : CycleOutcome.unequal (m.body q) := by
  intro e eq
  rw [m.body_pair] at eq
  apply h.scalene e
  exact (Real.sqrt_inj (RealPhase.sq_nonneg _) (RealPhase.sq_nonneg _)).mp eq

/-- No future motion or asymptotic velocity is a premise. -/
theorem Test.flight (h : Test m q v d a) :
    ∃ I p w b, m.CartesianMotion I p w ∧ Ici 0 ⊆ I ∧
      p 0 = m.body q ∧ w 0 = m.body v ∧ CycleTips.ordinary b ∧ ‖b-v‖ ≤ a ∧
      Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 b) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ e, d*(1+t) < RealPhase.dist (p t).pair e := by
  obtain ⟨I,z,c,e,r⟩ := ray h.start
  obtain ⟨b,l,k⟩ := terminal c e r h.start
  refine ⟨I,_,_,b,c.lift,r,by rw [e],by rw [e],h.box.ordinary k,k,?_,?_⟩
  · simpa only [m.body_pair] using slope c r l
  intro t ht
  rw [m.body_pair]
  exact lower c (r self_mem_Ici) e h.start (r ht) ht

theorem Test.hull (h : Test m q v d a) :
    Trace.hull m (m.body q,m.body v) = level m q v := by
  obtain ⟨I,p,w,b,c,r,x,y,o,_,l,_⟩ := h.flight
  have i := r self_mem_Ici
  have k := h.onLevel
  have u := h.unequal
  have s := h.outside
  rw [← x,← y] at k s ⊢
  rw [← x] at u
  rcases CycleOutcome.classify c i ((eventually_ge_atTop 0).mono fun _ t => r t) o l k
      ⟨0,i,u⟩ with ⟨_,_,g⟩ | ⟨n,ne,f,_⟩
  · exact g.1
  exact (s n ne (f _ i)).elim

/-- Every ordinary arc through the launch works, including arbitrarily
short ones. Neither the energy nor the angular vector is supplied. -/
theorem Test.determining (h : Test m q v d a) (c : m.CartesianMotion I p w)
    {s : ℝ} (i : s ∈ I) (x : p s = m.body q) (y : w s = m.body v) :
    equationsOf (Trace.arc I p w) = equationsOf (level m q v) ∧
    cartEquations (Trace.arc I p w) = cartEquations (level m q v) := by
  rw [Trace.exact_ideal c i, (Trace.same_equations c i).1, x,y, h.hull,
    ← Trace.equations h.onLevel.1, h.hull]
  exact ⟨rfl,rfl⟩

end
end Three.Outward
