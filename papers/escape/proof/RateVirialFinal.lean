import RateVirialDerivative

/-! At most one instantaneous rigid rotation on the entire ordinary interval for nonnegative energy. -/
namespace Three.RateVirial
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap ScaleRay RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


lemma rotation (a : m.Centered q) (b : m.Centered u) (h : instant q u) :
    ∃ ω,u=RealPhase.Data.Radial.rotated q ω := by
  obtain ⟨ω,x,y⟩:=h
  have e : u=RealPhase.Data.Radial.rotated q ω := by
    rw [←m.centered_body b,←m.centered_body (RealPhase.Data.Radial.spin_center a ω)]
    congr 1
    simp only [Triple.pair,RealPhase.Data.Radial.rotated,x,y,RealPhase.Data.Radial.subtract]
  exact ⟨ω,e⟩

lemma still (a : m.Centered q) (b : m.Centered u) (h : instant q u) : moment m q u=0 := by
  obtain ⟨ω,e⟩:=rotation a b h
  rw [e]
  simp only [moment,RealPhase.Data.Radial.rotated,dot_cycle,cross_self,zero_dot,mul_zero,
    zero_add]

theorem order (c : m.CartesianMotion I p w) (e : 0≤E)
    (f : ∀ t∈I,m.energy (p t) (w t)=E) :
    StrictMonoOn (fun t=>moment m (p t) (w t)) I := by
  intro s i t j k
  have g:=c.interval.Icc_subset i j
  have h (r) (a : r∈Icc s t) := virial c (g a) (f r (g a))
  obtain ⟨r,d,b⟩:=exists_hasDerivAt_eq_slope (fun u=>moment m (p u) (w u))
    (fun u=>2*E+m.potential (p u)) k
    (fun x a=>(h x a).continuousAt.continuousWithinAt) (fun x a=>h x (Ioo_subset_Icc_self a))
  have y:=add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two e)
    (positive m (c.apart r (g (Ioo_subset_Icc_self d))))
  rw [b] at y
  have v:=(lt_div_iff₀ (sub_pos.mpr k)).mp y
  rw [zero_mul] at v
  exact sub_pos.mp v

theorem unique (c : m.CartesianMotion I p w) (e : 0≤E)
    (f : ∀ t∈I,m.energy (p t) (w t)=E) :
    {t : ℝ | t∈I ∧ instant (p t) (w t)}.Subsingleton := by
  rintro s ⟨i,a⟩ t ⟨j,b⟩
  exact (order c e f).injOn i j ((still (c.center s i) (c.velocity s i) a).trans
    (still (c.center t j) (c.velocity t j) b).symm)

end
end Three.RateVirial
