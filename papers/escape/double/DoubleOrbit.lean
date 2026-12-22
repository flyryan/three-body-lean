import DoubleEntry

/-! The equations on the physical common time interval coincide with
the equations on the product of the two spatial levels and the line. -/
namespace Three.DoubleOrbit
noncomputable section
open RealPhase RealPhase.Data DoubleCode DoubleEntry DoubleProduct
open Outward.Example Filter Topology Set
variable {I : Set ℝ} {p w : ℝ → Triple}

abbrev level := m.shell (148343/60) ![180,90,0]
def rates : Fin 2 → ℝ := ![1,2]

lemma initial (x : p 0=P) (y : w 0=V₀) : (p 0,w 0)∈level := by
  rw [x,y,←Outward.Example.positions,←velocities,level,←shell_eq]
  exact passes.onLevel

lemma stays (c : m.CartesianMotion I p w) (i : 0∈I) (x : p 0=P) (y : w 0=V₀) :
    ∀ t∈I,(p t,w t)∈level := fun _ j => (m.shell_real _ _).2.1 c i j (initial x y)

def orbit (I : Set ℝ) (p w : ℝ → Triple) : Ideal Code where
  carrier := {f | ∀ t∈Sampled.times I 0 rates,Sampled.watch p w 0 rates t f=0}
  zero_mem' _ _ := map_zero _
  add_mem' h k t r := by rw [map_add,h t r,k t r,add_zero]
  smul_mem' a f h t r := by rw [smul_eq_mul,map_mul,h t r,mul_zero]

lemma read (c : m.CartesianMotion I p w) {t : ℝ} (j : t∈Sampled.times I 0 rates) :
    Sampled.watch p w 0 rates t = point t (states p w t) := by
  have eq (i) : 0+rates i*t=DoubleClock.rate (slot i)*t := by
    rw [zero_add];fin_cases i <;> rfl
  unfold Sampled.watch Sampled.point point
  congr 1
  funext k
  rcases k with _|⟨i,z⟩
  · rfl
  have a := c.project.ok _ (j i)
  simp only [mark,states,Sampled.mark,Option.elim_some,Sampled.readings,←eq]
  exact (TailPair.scalar_eq (z:=relative (p _,w _)) a z).symm

theorem product (c : m.CartesianMotion I p w) (ray : Ici 0 ⊆ I)
    (x : p 0=P) (y : w 0=V₀) : orbit I p w=laws level := by
  have i := ray self_mem_Ici
  have r := FastGrid.sample c (stays c i x y) 0 rates
  have sub : laws level ≤ orbit I p w := fun _ l t j => l t _ (r.stays _ j)
  obtain ⟨a,b,u,h,d,g,n,z⟩ := chart c ray x y
  have pass : ∀ f∈orbit I p w,DoubleTransfer.curve a b u f := by
    intro f k
    filter_upwards [z] with t l
    have j : Real.exp t∈Sampled.times I 0 rates := by
      intro j
      apply ray
      rw [mem_Ici,zero_add]
      apply mul_nonneg _ (Real.exp_pos _).le
      fin_cases j <;> norm_num [rates]
    rw [←l,←read c j]
    exact k _ j
  obtain ⟨v,q⟩ := DoubleTransfer.free h d g n _ pass
  have o : ExitSpatial.outside (p 0,w 0) := by
    rw [x,y,←Outward.Example.positions,←velocities];exact passes.outside
  let H := FastHead.spatial m (148343/60) (ExitSpatial.spin (initial x y) o)
  have ht : (equationsOf level).height=4 := by
    rw [←cartesian_count H.valid]
    exact (m.shell_real _ _).2.2.2.2
  exact le_antisymm (DoubleDimension.complete H ⟨_,initial x y⟩ ht sub q) sub

theorem germ (c : m.CartesianMotion I p w) (ray : Ici 0 ⊆ I)
    (x : p 0=P) (y : w 0=V₀) (f : Code)
    (l : ∀ᶠ t in 𝓝 (0:ℝ),Sampled.watch p w 0 rates t f=0) : f∈laws level := by
  rw [←product c ray x y]
  have i := ray self_mem_Ici
  have r := FastGrid.sample c (stays c i x y) 0 rates
  exact fun _ j => (r.timed (Sampled.times_open c.op) f).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => 0) analyticOnNhd_const (Sampled.times_interval c.interval)
    (Sampled.zero_mem i rates) l j

end
end Three.DoubleOrbit
