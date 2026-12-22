import PhaseMinimumBound

/-! The exact critical state conditions, including both rates and the midpoint. -/
namespace Three.PhaseMinimum
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {J T r₀ : ℝ}


lemma at_optimal (p : 0<T) (d : 0<J) (h : ℝ) :
    (h+T/optimal T J)*optimal T J^2-J=(h-floorEnergy T J)*optimal T J^2 := by
  rw [difference T h d (opt_pos p d)]
  have e : T*optimal T J=2*J:=mul_div_cancel₀ _ p.ne'
  rw [e,sub_self,zero_pow (by decide : 2≠0),zero_div,sub_zero]

lemma at_midpoint (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t true ℓ e P) (a : RealPhase.dist P.pair t=size m t ℓ)
    (g : Axial.H t P.pair=0) (h : ℝ) :
    capacity m t true h P-toll m t true ℓ=(h-threshold m t ℓ)*(size m t ℓ)^2 := by
  have u:=(PhasePotential.maximum w k.2.1 (base_valid k) (perp l k.2.2.1)).mpr g
  rw [capacity_base,u,a]
  exact at_optimal (sum_pos m t) (toll_pos m t true l) h

theorem necessary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t true e) : threshold m t ℓ≤h := by
  have p:=(positions (j:=true) (P:=r.1) (e:=e) (h:=h) l w).mp ⟨r.2,i⟩
  exact (estimate l w p.1 p.2).1

theorem critical (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    r∈SpinRates.states m (threshold m t ℓ) ℓ t true e ↔
      Layout m t true ℓ e r.1 ∧ RealPhase.dist r.1.pair t=size m t ℓ ∧
      Axial.H t r.1.pair=0 ∧
      r.2=rate m t true ℓ (B t r.1.pair) 0 0 := by
  constructor
  · intro i
    have p:=(positions (j:=true) (P:=r.1) (e:=e) (h:=threshold m t ℓ) l w).mp ⟨r.2,i⟩
    obtain ⟨a,g,d⟩:=(estimate l w p.1 p.2).2 rfl
    exact ⟨p.1,a,g,(boundary (U:=r.2) l w p.1 d).mp i⟩
  rintro ⟨k,a,g,u⟩
  have z:=at_midpoint l w k a g (threshold m t ℓ)
  rw [sub_self,zero_mul] at z
  exact (boundary (U:=r.2) l w k (sub_eq_zero.mp z).symm).mpr u

theorem euler (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    ¬PhaseRegion.Active t r ∧ LineLaunch.test m r := by
  obtain ⟨_,_,g,u⟩:=(critical l w).mp i
  have y:=PhaseRates.along m t true ℓ (B t r.1.pair) 0 0
  rw [zero_smul,←u] at y
  exact ⟨not_or.mpr ⟨not_not.mpr g,not_not.mpr y⟩,PhaseExclusion.midpoint i.1.1 w g y⟩

end
end Three.PhaseMinimum
