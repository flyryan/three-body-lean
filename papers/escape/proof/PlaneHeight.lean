import PlaneShift

/-! Four momentum shifts followed by one infinitesimal rotation
certify five independent equations on the chosen chart. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry
variable (m : Data) {P : Ideal Phase} (p : P.IsPrime) {r₀ : ℕ∞}
    (g : r₀=0 ∨ r₀=1 ∧ planeEq∈P)
    (n : minorXY∉P) (a : edgeP .x 1∉P)

include m p g n
lemma plane_rank1 : r₀≤P.height := by
  rcases g with g|⟨rfl,g⟩
  · rw [g];exact bot_le
  obtain ⟨D,w⟩ := m.rotate (show (0 : Fin 3)≠2 by decide)
  have d := w.change.law
  have t : D planeEq=minorXY := by
    rw [planeEq,d.sub,prodD d,prodD d,(w.pos .x).rest 1 (by decide) (by decide),
      (w.pos .x).second,(w.pos .y).rest 1 (by decide) (by decide),(w.pos .y).second,minorXY]
    ring
  simpa using gain d p g (by rw [t];exact n) (n:=0) (fun _ _ => bot_le)
include a

lemma plane_rank2 (k : m.L 2∈P) : r₀+1≤P.height := by
  have d := m.impulse_law (unit 0) 0
  have z : m.impulse (unit 0) 0 (m.L 2)∉P := by
    rw [m.impulse_L,cross_zero,add_zero]
    simpa [cross,unit] using a
  apply gain d p k z
  intro q r
  exact m.plane_rank1 q (g.imp id fun w => ⟨w.1,core_fixed d (m.impulse_plane _ _) w.2⟩) (fun h => n (r h))

lemma plane_rank3 (k : m.L 2∈P) (b : m.L 0∈P) : r₀+2≤P.height := by
  have d := m.impulse_law (unit 2) 0
  have z : m.impulse (unit 2) 0 (m.L 0)∉P := by
    rw [m.impulse_L,cross_zero,add_zero]
    simpa [cross,unit] using a
  have t : m.impulse (unit 2) 0 (m.L 2)=0 := by
    rw [m.impulse_L,cross_zero,add_zero]
    simp [cross,unit]
  rw [show r₀+2=r₀+1+1 by rw [add_assoc];norm_num]
  apply gain d p b z
  intro q r
  exact m.plane_rank2 q (g.imp id fun w => ⟨w.1,core_fixed d (m.impulse_plane _ _) w.2⟩) (fun h => n (r h))
    (fun h => a (r h)) (core_fixed d t k)

lemma plane_rank4 (k : ∀ i, m.L i∈P) : r₀+3≤P.height := by
  let u := (-edgeP .y 1) • (unit 2:V Phase)
  let v := edgeP .x 1 • (unit 2:V Phase)
  have d := m.impulse_law u v
  have z : m.impulse u v (m.L 1)=minorXY := by
    rw [m.impulse_L]
    simp [cross,unit,u,v,minorXY]
    ring
  have t : m.impulse u v (m.L 2)=0 := by rw [m.impulse_L]; simp [cross,unit,u,v]
  have b : m.impulse u v (m.L 0)=0 := by rw [m.impulse_L]; simp [cross,unit,u,v]; ring
  rw [show r₀+3=r₀+2+1 by rw [add_assoc];norm_num]
  apply gain d p (k 1) (by rw [z];exact n)
  intro q r
  exact m.plane_rank3 q (g.imp id fun w => ⟨w.1,core_fixed d (m.impulse_plane _ _) w.2⟩) (fun h => n (r h))
    (fun h => a (r h)) (core_fixed d t (k _)) (core_fixed d b (k _))

lemma plane_rank5 {h} (c : m.joint h 0≤P) (e : radialY∉P) : r₀+4≤P.height := by
  obtain ⟨b,k⟩ := joint_le.mp c
  have d := m.impulse_law 0 (edgeP .y)
  have z : m.impulse 0 (edgeP .y) (m.H-sc h)∉P := by
    rw [m.impulse_H,dot_zero,zero_add]
    exact e
  have t (i) : m.impulse 0 (edgeP .y) (m.L i)=0 := by
    rw [m.impulse_L,cross_zero,cross_self,add_zero];rfl
  rw [show r₀+4=r₀+3+1 by rw [add_assoc];norm_num]
  apply gain d p b z
  intro q r
  exact m.plane_rank4 q (g.imp id fun w => ⟨w.1,core_fixed d (m.impulse_plane _ _) w.2⟩) (fun h => n (r h))
    (fun h => a (r h)) (fun i => core_fixed d (t i) (by simpa using k i))

omit g in
lemma lower_zero {h} (c : m.joint h 0≤P) (e : radialY∉P) : 4≤P.height := by
  simpa using m.plane_rank5 p (Or.inl (rfl : (0:ℕ∞)=0)) n a c e

omit g in
lemma plane_height {h} (j : P∈(Ideal.span (m.planeSet h)).minimalPrimes)
    (e : radialY∉P) : P.height=5 ∧
    ∃ Q∈(m.joint h 0).minimalPrimes, Q<P ∧ Q.height=4 := by
  obtain ⟨b,c⟩ := (m.plane_le).mp j.1.2
  have lower := m.plane_rank5 p (Or.inr ⟨(rfl : (1:ℕ∞)=1),b⟩) n a c e
  rw [show (1:ℕ∞)+4=5 by norm_num] at lower
  have top := le_antisymm (m.plane_upper j) lower
  obtain ⟨Q,q,l⟩ := Ideal.exists_minimalPrimes_le c
  have h4 := le_antisymm (joint_upper q) (m.lower_zero q.1.1
    (fun t => n (l t)) (fun t => a (l t)) q.1.2 (fun t => e (l t)))
  refine ⟨top,Q,q,lt_of_le_of_ne l ?_,h4⟩
  intro w
  rw [w,top] at h4
  norm_num at h4

#print axioms plane_height
end
end Three.RealPhase.Data
