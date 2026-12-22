import RadialFour
import RadialThreshold

/-! A nonzero angular vector leaves two angular constraints
that can be removed by rotations of all four vectors together. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial
variable {m : Data} {D : Phase → Phase} {ℓ ω : V ℝ} {h : ℝ} {i j : Fin 3}

lemma holdAll (a : m.Spin ω D) (g) : D (eval₂Hom sc all g)=0 :=
  Three.Radial.fixed a.change.law a.const (fun i => Shape.fixed a _ (all_mem i)) g

lemma holdS (a : m.Spin ω D) (r) : D (m.S-sc r)=0 := by
  rw [a.change.law.sub,a.const,S,dif_sq a.change.law,a.angle,dot_comm m.L,
    cross_dot_r,mul_zero,sub_zero]

lemma holdH (a : m.Spin ω D) (r) : D (m.H-sc r)=0 := by
  rw [a.change.law.sub,a.const,a.energy,sub_zero]

lemma turnL (a : m.Spin (Data.axis i j) D) (t : i≠j) : Turns D i j m.L :=
  turns_of_move t (by rw [Moves,turn,zero_smul,zero_add,a.angle])

lemma spin_drop (l : ℓ≠0) {g} (y : eval₂Hom sc all g∈Full m h ℓ) :
    ∃ Q : Ideal Phase, Q.IsPrime ∧ Q≤Full m h ℓ ∧ Q.height≤2 ∧ m.H-sc h∈Q ∧
      m.S-sc (ℓ ⋆₃ ℓ)∈Q ∧ eval₂Hom sc all g∈Q := by
  have p := full_prime m h ℓ
  obtain ⟨r,t⟩ := joint_le.mp (level_below (Set.Subset.refl (m.shell h ℓ)))
  obtain ⟨j,v⟩ := exists_coord l
  obtain ⟨i,k,hi,hk,hki⟩ := axes j
  obtain ⟨D,d⟩ := m.spin (Data.axis i j)
  obtain ⟨E,e⟩ := m.spin (Data.axis k j)
  have out := level_out p v (t j)
  obtain ⟨Q,q,b,u,r'⟩ := drop_two (v:=fun i => m.L i-sc (ℓ i)) (n:=2) p
    (by rw [full_height];norm_num) (t k) (t i) d.change.law e.change.law
    (by rw [d.change.law.sub,d.const,(turnL d hi).rest k hki hk,sub_zero])
    (by rw [d.change.law.sub,d.const,(turnL d hi).first,sub_zero];exact out)
    (by rw [e.change.law.sub,e.const,(turnL e hk).first,sub_zero];exact out)
  exact ⟨Q,q,b,u,r' _ r (holdH d _) (holdH e _),r' _ (magnitude t) (holdS d _) (holdS e _),
    r' _ y (holdAll d _) (holdAll e _)⟩

#print axioms spin_drop
end
end Three.RealPhase.Data.Radial
