import AngleRank
import JointResult

/-! Reduction of every nonzero angular vector, without an arithmetic
assumption, to the product-level problem. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Symmetry

def residual (m : Data) (c : ℝ) := if c=0 then m.H else m.H*m.S-sc c

variable {m : Data} {P J : Ideal Phase} {ℓ : V ℝ} {h : ℝ}

lemma in_angle (m : Data) (i) (r : ℝ) : m.L i-sc r∈m.byAngle.range := by
  exact ⟨X i-C r,by rw [byAngle,map_sub,eval₂Hom_X',eval₂Hom_C]⟩

lemma norm_angle (m : Data) (r : ℝ) : m.S-sc r∈m.byAngle.range := by
  have k (i) : m.L i∈m.byAngle.range := ⟨X i,eval₂Hom_X' _ _ _⟩
  exact m.byAngle.range.sub_mem (Inside.dot k k) ⟨C r,eval₂Hom_C _ _ r⟩

lemma Stage.drop_angles (p : P.IsPrime) (j : J.IsPrime) (l : ℓ≠0)
    (a : ∀ i, m.L i-sc (ℓ i)∈J) (sub : J≤P) :
    ∃ U W : Ideal Phase, m.Stage P J U W 2 1 ∧ m.S-sc (ℓ ⋆₃ ℓ)∈W ∧
      ∀ f∈J, m.isotropic f → f∈W := by
  obtain ⟨j',v⟩ := exists_coord l
  obtain ⟨i,k,hi,hk,hki⟩ := axes j'
  obtain ⟨D,t⟩ := m.rotate hi
  obtain ⟨E,s⟩ := m.rotate hk
  have angles (i) := sub (a i)
  have out := level_out p v (angles j')
  have b := two_nonzero p angles v
  have tr : Transverse D J := t.crosses (a i) (fun u => out (sub u)) (fun u => b i (sub u))
  have m₁ : D (m.L i-sc (ℓ i))∉P := by
    rwa [t.change.law.sub,t.const,sub_zero,t.angular.first]
  have r := (start p j sub a).step t.change tr (a i) m₁ (m.in_angle i _)
  have ak := core_fixed t.change.law (show D (m.L k-sc (ℓ k))=0 by
    rw [t.change.law.sub,t.const,t.angular.rest k hki hk,sub_zero]) (a k)
  have inc := (core_le t.change.law J).trans sub
  have sk : Transverse E (core t.change.law J) :=
    s.crosses ak (fun u => out (inc u)) (fun u => b k (inc u))
  have m₂ : E (m.L k-sc (ℓ k))∉core t.change.law P := by
    rw [s.change.law.sub,s.const,sub_zero,s.angular.first]
    exact fun u => out (core_le t.change.law P u)
  have fix (f) (u : f∈J) (h : m.isotropic f) :=
    core_fixed s.change.law (h s) (core_fixed t.change.law (h t) u)
  exact ⟨_,_,r.step s.change sk ak m₂ (m.in_angle k _),
    fix _ (magnitude a) (m.norm_fixed _),fix⟩

lemma Dilation.leave {D} (d : m.Dilation D) (l : ℓ≠0)
    (a : m.H-sc h∈J) (b : m.S-sc (ℓ ⋆₃ ℓ)∈J) :
    m.residual (h*(ℓ ⋆₃ ℓ))∈core d.change.law J := by
  rw [residual]
  split
  next u =>
    have z := (mul_eq_zero.mp u).resolve_right (norm_positive l).ne'
    have e : m.H∈J := by simpa [z] using a
    intro n
    induction n with
    | zero => exact e
    | succ n ih =>
      have eq (k : ℕ) (x : Phase) : D^[k] (-(2*x))= -(2*D^[k] x) := by
        induction k with
        | zero => rfl
        | succ k g =>
          rw [Function.iterate_succ_apply',g,d.change.law.neg,two_mul,d.change.law.add,
            ←two_mul,Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply,d.energy,eq]
      exact J.neg_mem (J.mul_mem_left _ ih)
  next =>
    apply core_fixed d.change.law
    · rw [d.change.law.sub,d.product,d.const,sub_zero]
    · have v := J.add_mem (J.mul_mem_right m.S a) (J.mul_mem_left (sc h) b)
      rwa [sub_mul,mul_sub,sub_add_sub_cancel,←map_mul] at v

theorem drop_all (p : P.IsPrime) (j : J.IsPrime) (l : ℓ≠0)
    (a : m.joint h ℓ≤J) (sub : J≤P) :
    ∃ U W : Ideal Phase, m.Stage P J U W 3 0 ∧ m.residual (h*(ℓ ⋆₃ ℓ))∈W := by
  obtain ⟨e,v⟩ := joint_le.mp a
  obtain ⟨U,W,b,r,f⟩ := Stage.drop_angles p j l v sub
  obtain ⟨D,d⟩ := m.scaling
  have out := level_out b.prime (norm_positive l).ne' (b.sub r)
  have tr : Transverse D W := d.positive_cut d.square r (fun x => out (b.sub x))
  have g : D (m.S-sc (ℓ ⋆₃ ℓ))∉U := by
    rw [d.change.law.sub,d.const,sub_zero,d.square]
    exact twice_out b.prime out
  exact ⟨_,_,b.step d.change tr r g (m.norm_angle _),
    d.leave l (f _ e (m.energy_fixed h)) r⟩

lemma residual_nonzero (m : Data) (c : ℝ) : m.residual c≠0 := by
  rw [residual]
  split
  · obtain ⟨r,a,u,_⟩ := m.realize_joint 1 0
    intro z
    have b := read_energy a
    rw [z,map_zero,u] at b
    exact zero_ne_one b
  next n =>
    obtain ⟨r,a,u,_⟩ := m.realize_joint 0 0
    intro z
    have b := congrArg (observe (relative r)) z
    rw [map_sub,map_mul,read_energy a,u,zero_mul,read_scalar a,map_zero,sub_eq_zero] at b
    exact n b.symm

lemma residual_rank {c} (p : P.IsPrime) (b : m.residual c∈P) : 1≤P.height := by
  have : (⊥:Ideal Phase)<P := bot_lt_iff_ne_bot.mpr
    (fun e => m.residual_nonzero c (Ideal.mem_bot.mp (e ▸ b)))
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime this

/-- All nonzero prescribed angular vectors, including every energy. -/
theorem any_joint_lower (p : P.IsPrime) (l : ℓ≠0) (a : m.joint h ℓ≤P) :
    4≤P.height := by
  obtain ⟨U,W,f,v⟩ := drop_all p p l a le_rfl
  have e := residual_rank f.prime (f.sub v)
  have g := add_le_add_left e (↑(3:ℕ) : ℕ∞)
  rw [show (1:ℕ∞)+↑(3:ℕ)=4 by norm_num] at g
  exact g.trans f.height

theorem any_joint_height (l : ℓ≠0) (e : P∈(m.joint h ℓ).minimalPrimes) :
    P.height=4 := le_antisymm (joint_upper e) (any_joint_lower e.1.1 l e.1.2)

#print axioms drop_all
#print axioms any_joint_height
end
end Three.RealPhase.Data
