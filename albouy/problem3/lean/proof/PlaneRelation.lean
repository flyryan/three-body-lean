import FreePlanes

/-! If an invariant fifth restriction imposes a position equation,
the whole component is already cut out by a condition on the plane. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

def area (r : Snapshot) := (r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)
def planeMap : Normals →+* Phase := embedQ.comp atArea

lemma restrict_minimal (p : P.IsPrime) (k : P.height≤5)
    (j : m.joint h ℓ≤P) {f : R} (n : f≠0) (t : f∈projection P) :
    (∀ J : Ideal Phase, J.IsPrime → m.joint h ℓ≤J → J<P → embedQ f∉J) ∧
      P∈(m.joint h ℓ ⊔ Ideal.span {embedQ f}).minimalPrimes := by
  have v : pos f≠0 := fun e => n (pos_inj (show positions f=positions 0 by
    rw [map_zero];exact congrArg Subtype.val e))
  have a (J : Ideal Phase) (q : J.IsPrime) (b : m.joint h ℓ≤J) (y : J<P) : embedQ f∉J :=
    (shell_rank q (rank_step p q y (n:=4) (by norm_num;exact k)) b).2 _ v
  refine ⟨a,⟨p,sup_le j (P.span_singleton_le_iff_mem.mpr t)⟩,?_⟩
  intro J g le
  obtain ⟨b,c⟩ := sup_le_iff.mp g.2
  exact Classical.byContradiction fun d =>
    a J g.1 b (lt_of_le_not_ge le d) (J.span_singleton_le_iff_mem.mp c)

lemma scaled_area (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) {f} (e : f∈projection P) (a b : V ℝ)
    (r) (t : r∈piece S P) (z : ℝ) : eval (z • area r) (inNormal a b f)=0 := by
  rw [eval_normal,area,shear,shear]
  exact within s p u k t _ _ _ _ _ e

lemma cut_mem (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) {f} (e : f∈projection P) (a b : V ℝ) :
    planeMap (inNormal a b f)∈P := by
  rw [←piece_equations p]
  rintro _ ⟨r,t,rfl⟩
  rw [planeMap,RingHom.comp_apply,applyQ (s t.1).1,pair_eq,eval_area]
  simpa only [one_smul,area] using scaled_area s p u k e a b r t 1

theorem imposed_plane (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) (z : ¬Horizontal P) :
    ∃ F : Normals, F≠0 ∧ atArea F≠0 ∧ (∀ r∈piece S P, ∀ t : ℝ, eval (t • area r) F=0) ∧
      planeMap F∈P ∧ (∀ J : Ideal Phase, J.IsPrime → m.joint h ℓ≤J → J<P → planeMap F∉J) ∧
      P∈(m.joint h ℓ ⊔ Ideal.span {planeMap F}).minimalPrimes := by
  obtain ⟨f,t,i,w⟩ := visible p.1.1 z
  have e : f∈projection P := t
  have v : f≠0 := by
    rintro rfl
    apply w
    rw [map_zero,map_zero,map_zero]
    exact P.zero_mem
  obtain ⟨a,b,n⟩ := visible_normal v
  have g := cut_mem s p u k e a b
  exact ⟨_,fun l => n (by rw [l,map_zero]),n,scaled_area s p u k e a b,g,
    restrict_minimal p.1.1 k ((level_below s).trans p.1.2) n g⟩

theorem vertical (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) (z : ¬Horizontal P) :
    ByEquation planeMap P (m.joint h ℓ) := by
  obtain ⟨F,n,_,_,g,a,b⟩ := imposed_plane s p u k z
  exact ⟨F,n,g,a,b⟩

#print axioms imposed_plane
#print axioms vertical
end
end Three.RealPhase.Data.Restriction
