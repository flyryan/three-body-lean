import OneComponent

/-! A fifth algebraic restriction would have to be genuinely new.
For nonzero angular momentum, any persistent family with height below
six has exactly the same equations as the whole real level. -/
namespace Three.RealPhase.Data
noncomputable section
open Set
def shell (m : Data) (h : ℝ) (ℓ : V ℝ) : Set Snapshot :=
  {r | m.Valid r ∧ m.energy r.1 r.2=h ∧ m.angular r.1 r.2=ℓ}

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal Phase}
lemma shell_valid : ∀ r∈m.shell h ℓ, m.Valid r := fun _ k => k.1
lemma shell_h : ∀ r∈m.shell h ℓ, m.energy r.1 r.2=h := fun _ k => k.2.1
lemma shell_l : ∀ r∈m.shell h ℓ, m.angular r.1 r.2=ℓ := fun _ k => k.2.2

lemma point_on (k : r∈m.shell h ℓ) :
    m.joint h ℓ≤RingHom.ker (observe (relative r)) := by
  apply joint_le.mpr
  constructor
  · rw [RingHom.mem_ker,map_sub,read_energy k.1,read_scalar k.1,k.2.1,sub_self]
  intro i
  rw [RingHom.mem_ker,map_sub,read_scalar k.1,sub_eq_zero]
  exact congrFun ((read_angular k.1).trans k.2.2) i

lemma prime_on_shell (p : P∈(m.joint h ℓ).minimalPrimes) :
    P≤equationsOf (m.shell h ℓ) := by
  rintro f t _ ⟨r,y,rfl⟩
  have := RingHom.ker_isPrime (observe (relative r))
  obtain ⟨Q,q,k⟩ := Ideal.exists_minimalPrimes_le (point_on y)
  rw [joint_unique p q] at t
  exact k t

lemma shell_le (a : S ⊆ m.shell h ℓ) : equationsOf (m.shell h ℓ)≤equationsOf S :=
  fun _ k _ t => k _ (Set.image_mono a t)
lemma level_below (a : S ⊆ m.shell h ℓ) : m.joint h ℓ≤equationsOf S :=
  le_trans (joint_le.mpr ⟨(fixed_H shell_valid).mpr shell_h,(fixed_L shell_valid).mpr shell_l⟩)
    (shell_le a)

theorem level_density (a : S ⊆ m.shell h ℓ) (l : ℓ≠0) (s : m.Persists S)
    (t : (equationsOf S).height≤5) :
    equationsOf S=equationsOf (m.shell h ℓ) ∧
      equationsOf S∈(m.joint h ℓ).minimalPrimes := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (a k).1
  rcases joint_gap l (level_below a) (invariant_set v s) with ⟨_,P,p,q⟩|bad
  · have g := prime_on_shell q
    have c := shell_le a
    have u := p.1.2
    exact ⟨le_antisymm (u.trans g) c,le_antisymm u (g.trans c) ▸ q⟩
  exact False.elim ((by norm_num : ¬(6:ℕ∞)≤5) (bad.trans t))

theorem cartesian_density (a : S ⊆ m.shell h ℓ) (l : ℓ≠0) (s : m.Persists S)
    (t : (cartEquations S).height≤5) :
    cartEquations S=cartEquations (m.shell h ℓ) := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (a k).1
  rw [cartesian_count v] at t
  rw [cart_comap v,cart_comap shell_valid,(level_density a l s t).1]

theorem proper_six (a : S ⊆ m.shell h ℓ) (l : ℓ≠0) (s : m.Persists S)
    (extra : ∃ f∈cartEquations S, f∉cartEquations (m.shell h ℓ)) :
    6≤(cartEquations S).height := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (a k).1
  rcases cartesian_gap v (h:=h) (ℓ:=ℓ) (fun _ k => (a k).2.1)
      (fun _ k => (a k).2.2) l s with u|u
  · obtain ⟨f,k,w⟩ := extra
    rw [cartesian_density a l s (by rw [u];norm_num)] at k
    exact False.elim (w k)
  exact u

theorem closed_six (a : S ⊂ m.shell h ℓ) (l : ℓ≠0) (s : m.Persists S)
    (closed : m.algebraicOnEnergy h S) : 6≤(cartEquations S).height := by
  apply proper_six a.1 l s
  obtain ⟨n,f,g⟩ := closed
  obtain ⟨r,k,w⟩ := Set.exists_of_ssubset a
  have b : ¬∀ i, MvPolynomial.eval (cartVars r) (f i)=0 :=
    fun z => w ((g r k.1).mpr ⟨k.2.1,z⟩)
  obtain ⟨i,u⟩ := not_forall.mp b
  exact ⟨f i,fun t v => ((g t (a.1 v).1).mp v).2 i,fun z => u (z r k)⟩

#print axioms prime_on_shell
#print axioms level_density
#print axioms cartesian_density
#print axioms closed_six
end
end Three.RealPhase.Data
