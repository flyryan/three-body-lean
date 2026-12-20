module

public import MassPath.Result
public import EqualStep.Criterion

@[expose] public section
noncomputable section
namespace MassCount
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

open Tilt Horizon Beam Compass EqualStep
variable {m : Vec ℝ} {G : ℝ}

/-- Unit-spaced velocity diagram. -/
def four : Row Label ℝ := fun i=>![idx i,0,0]

theorem distinct : Four.Apart four := by
  intro i j h e
  apply h
  apply Fin.ext
  have c : (i.val:ℝ)=j.val := congrFun e 0
  exact_mod_cast c

theorem step : Spaced four := by
  intro i
  funext j
  fin_cases j <;> simp [four,idx]

/-- Any label order which puts matching masses at reflected sites
produces an actual exception. -/
theorem turn (p : ∀ i,0<m i) (π : Equiv.Perm Label)
    (a : m (π 0)=m (π 3)) (b : m (π 1)=m (π 2)) : ¬Restriction m := by
  intro r
  obtain ⟨T,q,v,k⟩:=(criterion zero_lt_one (m:=m ∘ π)
    (fun i=>p (π i)) distinct step).mpr ⟨a,b⟩
  have s : Separate (fun i=>1*(m ∘ π) i) (Ioi T) q v four :=
    ⟨k.physical,eventually_gt_atTop T,distinct,k.linear⟩
  have d := Oar.transfer π.symm s
  rw [show (fun i=>1*(m ∘ π) i) ∘ π.symm=(fun i=>1*m i) by
      funext i; simp] at d
  apply k.changes
  obtain ⟨e,u,c⟩:=step.straight distinct
  have f : ∀ᶠ t in atTop, ∃ n : V ℝ,n≠0 ∧ ∀ i j, (q t (π.symm i)-q t (π.symm j)) ⬝ᵥ n=0 := by
    filter_upwards [eventually_gt_atTop T] with t j
    obtain ⟨n,x,w⟩:=k.planar t j
    exact ⟨n,x,fun i l=>w _ _⟩
  obtain ⟨n,t,u⟩:=r zero_lt_one p isOpen_Ioi isPreconnected_Ioi d.run.apart d.run.first
    (fun t h i=>by rw [←Four.acceleration_formula];exact hasDerivAt_pi.mp (d.run.second t h) i)
    d.late d.away d.limit f ⟨e,u,fun i j=>c _ _⟩
  exact ⟨n,t,fun t w i j=>by simpa using u t w (π i) (π j)⟩

end MassCount
