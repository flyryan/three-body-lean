import PlanarAllPivot

/-! The shortest generic linear test at fixed planar energy and angular momentum. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

theorem vanishing (l : compatible n ℓ) (q : f ∈ equationsOf (slice m h ℓ n)) (v : r ∈ slice m h ℓ n) (N : ℕ) :
    contact m r N f := by
  intro i bound
  clear bound
  have y : m.derivative^[i] f ∈ equationsOf (slice m h ℓ n) := by
    induction i with
    | zero => exact q
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact invariant_set (m:=m) (S:=slice m h ℓ n) (fun _ k => k.1.1)
        (PlaneGap.properties m h l).1 _ ih
  exact y _ ⟨r,v,rfl⟩

variable [Fintype ι]

theorem common (m : Data) (h : ℝ) (l : compatible n ℓ) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (slice m h ℓ n) ∧
      ∀ r ∈ slice m h ℓ n, observe (relative r) b ≠ 0 →
        sufficient m.derivative (observe (relative r)) sc F
          (equationsOf (slice m h ℓ n)) (Fintype.card ι) := by
  obtain ⟨b,j,g⟩ := PlanarAll.pivot (m:=m) (h:=h) l Finset.univ F
  exact ⟨b,j,fun z u t w => ⟨g z u t w,fun k => vanishing l k u _⟩⟩

theorem least {F : ι → Phase} (v : r ∈ slice m h ℓ n)
    (a : separates sc F (equationsOf (slice m h ℓ n)))
    (u : sufficient m.derivative (observe (relative r)) sc F
      (equationsOf (slice m h ℓ n)) d) : Fintype.card ι ≤ d :=
  Window.necessary (g:=sc) m.law m.Dconst (read_scalar v.1.1) a u

end
end Three.PlanarAll
