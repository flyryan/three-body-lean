import LevelData

/-! On prescribing a nonzero energy, a second invariant condition has
to come from the angular momentum. Scaling also applies to a single
nonzero angular component or to the squared angular momentum. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial

def level (x : Phase) (r : ℝ) : Ideal Phase := Ideal.span {x-sc r}
def byAngle (m : Data) : MvPolynomial (Fin 3) ℝ →+* Phase := eval₂Hom sc m.L
def byEnergy (m : Data) : Polynomial ℝ →+* Phase := Polynomial.eval₂RingHom sc m.H

variable {m : Data} {P J : Ideal Phase} {r : ℝ} {x : Phase} {D : Phase → Phase}

lemma at_level : x-sc r∈level x r := Ideal.subset_span (Set.mem_singleton _)
lemma level_le : level x r≤P ↔ x-sc r∈P := P.span_singleton_le_iff_mem

lemma level_conserved (m : Data) (x : Phase) (v : x∈m.relation.range) (r : ℝ) :
    ({x-sc r} : Set Phase)⊆m.relation.range :=
  Set.singleton_subset_iff.mpr (m.relation.range.sub_mem v (m.scalar_mem r))

lemma in_classical {ι : Type} {g : ι → Phase} (l : ∀ i, g i∈m.relation.range)
    (F : MvPolynomial ι ℝ) : eval₂Hom sc g F∈m.relation.range := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [eval₂Hom_C];exact m.scalar_mem r
  | add f h a b => rw [map_add];exact m.relation.range.add_mem a b
  | mul_X f i a => rw [map_mul,eval₂Hom_X'];exact m.relation.range.mul_mem a (l i)

lemma reads_scalar {ι : Type} (g : ι → Phase) (J : Ideal Phase) (r : ℝ) :
    Reads (eval₂Hom sc g) J (sc r) :=
  ⟨C r,by rw [eval₂Hom_C,sub_self];exact J.zero_mem⟩
lemma reads_input {ι : Type} (g : ι → Phase) (J : Ideal Phase) (i : ι) :
    Reads (eval₂Hom sc g) J (g i) :=
  ⟨X i,by rw [eval₂Hom_X',sub_self];exact J.zero_mem⟩
lemma reads_level {ι : Type} (g : ι → Phase) (x : Phase) (r : ℝ) :
    Reads (eval₂Hom sc g) (level x r) x :=
  ⟨C r,by rw [eval₂Hom_C];exact at_level⟩

theorem energy_support (p : P.IsPrime) (nonzero : r≠0) (a : m.H-sc r∈P) :
    m.Supports 1 P (level m.H r) := by
  obtain ⟨D,d⟩ := m.scaling
  have out := level_out p nonzero a
  intro J sub l
  have h := sub (at_level (x:=m.H) (r:=r))
  refine Cuts.step d.change (d.energy_cut h (fun x => out (l x))) h ?_ (Cuts.zero _ _)
  rw [d.change.law.sub,d.const,sub_zero,d.energy]
  exact fun u => twice_out p out (P.neg_mem_iff.mp u)

theorem plus_support (p : P.IsPrime) (nonzero : r≠0) (a : x-sc r∈P)
    (d : m.Dilation D) (w : D x=2*x) : m.Supports 1 P (level x r) := by
  have out := level_out p nonzero a
  intro J sub l
  have h := sub (at_level (x:=x) (r:=r))
  refine Cuts.step d.change (d.positive_cut w h (fun t => out (l t))) h ?_ (Cuts.zero _ _)
  rw [d.change.law.sub,d.const,sub_zero,w]
  exact twice_out p out

theorem square_support (p : P.IsPrime) (nonzero : r≠0) (a : m.S-sc r∈P) :
    m.Supports 1 P (level m.S r) := by
  obtain ⟨D,d⟩ := m.scaling
  exact plus_support p nonzero a d d.square

lemma square_mem (a : x-sc r∈J) : x*x-sc (r*r)∈J := by
  rw [map_mul,show x*x-sc r*sc r=(x+sc r)*(x-sc r) by ring]
  exact J.mul_mem_left _ a

theorem component_support (p : P.IsPrime) {i} (nonzero : r≠0) (a : m.L i-sc r∈P) :
    m.Supports 1 P (level (m.L i) r) := by
  obtain ⟨D,d⟩ := m.scaling
  have w : D (m.L i*m.L i)=2*(m.L i*m.L i) := by
    rw [prodD d.change.law,d.angular,two_mul]
  have v := plus_support p (mul_ne_zero nonzero nonzero) (square_mem a) d w
  exact fun J l => v J (level_le.mpr (square_mem (level_le.mp l)))

theorem energy_level (p : P.IsPrime) (h : P.height=2) (nonzero : r≠0) (a : m.H-sc r∈P) :
    m.Invariant P ↔ ByEquation m.byAngle P (level m.H r) := by
  exact (energy_support p nonzero a).classify p (by simpa) (level_le.mpr a) (by simp)
    (m.level_conserved _ m.energy_mem _) (in_classical m.angular_mem) (reads_scalar _ _)
    (reads_level _ _ _) (reads_input _ _)

theorem square_level (p : P.IsPrime) (h : P.height=2) (nonzero : r≠0) (a : m.S-sc r∈P) :
    m.Invariant P ↔ ByEquation m.relation P (level m.S r) := by
  refine (square_support p nonzero a).classify p (by simpa) (level_le.mpr a) (by simp)
    (m.level_conserved _ m.S_mem _) (fun F => ⟨F,rfl⟩) ?_ ?_ ?_
  · intro b; change Reads _ _ (C (line b)); rw [←m.rel_C];exact Reads.exact_value _
  · rw [←m.rel_H];exact Reads.exact_value _
  · intro i;rw [←m.rel_L];exact Reads.exact_value _

def remaining (m : Data) (i j : Fin 3) : Phase := if j=i then m.H else m.L j
def byRemaining (m : Data) (i : Fin 3) : MvPolynomial (Fin 3) ℝ →+* Phase := eval₂Hom sc (m.remaining i)

theorem component_level (p : P.IsPrime) (h : P.height=2) {i} (nonzero : r≠0)
    (a : m.L i-sc r∈P) :
    m.Invariant P ↔ ByEquation (m.byRemaining i) P (level (m.L i) r) := by
  have l (j) : m.remaining i j∈m.relation.range := by
    unfold remaining
    split
    · exact m.energy_mem
    · exact m.angular_mem _
  refine (component_support p nonzero a).classify p (by simpa) (level_le.mpr a) (by simp)
    (m.level_conserved _ (m.angular_mem i) _) (in_classical l) (reads_scalar _ _) ?_ ?_
  · simpa [level,remaining,byRemaining] using reads_input (m.remaining i) (level (m.L i) r) i
  · intro j
    by_cases e : j=i
    · subst j;exact reads_level _ _ _
    · simpa [level,remaining,byRemaining,e] using reads_input (m.remaining i) (level (m.L i) r) j

#print axioms energy_level
#print axioms square_level
#print axioms component_level
end
end Three.RealPhase.Data
