import ScaleFamilyFinal

/-! Newtonian similarity at fixed G. Scale length by a², velocity by 1/a, and time by a³. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


def change (a : ℝ) (r : Snapshot) : Snapshot :=
  (times3 (a^2) r.1, times3 a⁻¹ r.2)

theorem undo (k : 0<a) (r : Snapshot) : change a (change a⁻¹ r) = r := by
  simp only [change,twice,inv_inv]
  rw [← mul_pow,mul_inv_cancel₀ k.ne',one_pow,inv_mul_cancel₀ k.ne',unit3,unit3]

theorem valid (k : 0<a) (v : m.Valid r) : m.Valid (change a r) :=
  ⟨apart v.1 (by positivity),center v.2.1 _,center v.2.2 _⟩

theorem energy (m : Data) (k : 0<a) (r : Snapshot) :
    m.energy (change a r).1 (change a r).2 = (a⁻¹)^2*m.energy r.1 r.2 := by
  simp only [change,Data.energy,kin,pot m (show 0<a^2 by positivity)]
  ring

theorem angular (m : Data) (k : 0<a) (r : Snapshot) :
    m.angular (change a r).1 (change a r).2 = a • m.angular r.1 r.2 := by
  rw [change,ang,show a^2*a⁻¹=a by field_simp]

theorem level (k : 0<a) (h : z ∈ WeakRank.level m r) :
    change a z ∈ WeakRank.level m (change a r) := by
  refine ⟨valid k h.1,?_,?_⟩
  · rw [energy m k,energy m k,h.2.1]
  rw [angular m k,angular m k,h.2.2]

theorem inverse (k : 0<a) (h : z ∈ WeakRank.level m (change a r)) :
    change a⁻¹ z ∈ WeakRank.level m r := by
  have e := level (inv_pos.mpr k) h
  have w := undo (inv_pos.mpr k) r
  rw [inv_inv] at w
  rwa [w] at e

end
end Three.KeplerScale
