import GramPositions

/-! If the three distances have no algebraic relation, removing
orientation lowers the position height all the way to zero. For
a proper enlargement, exactly six velocity constraints remain. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open MvPolynomial Symmetry Restriction Family
variable {m : Data} {h : ℝ} {S T : Set Snapshot}

lemma inherited (s : S ⊆ m.shell h 0) (e : Envelope m h S T)
    {f : R} (w : f∈squared.range) (k : f∈positionEquations S) : f∈positionEquations T := by
  rw [Tilt.proj_eq (m:=m) (fun _ i => (s i).1)] at k
  rw [Tilt.proj_eq (m:=m) (fun _ i => (e.level i).1)]
  have b : Ideal.span {embedQ f}≤equationsOf S :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr k)
  change embedQ f∈equationsOf T
  apply e.universal _ b _ (Ideal.mem_span_singleton.mpr (dvd_refl _))
  intro ω D a g l
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp l
  rw [prodD a.change.law,Pos.equivariant a,square_fixed ω _ w,map_zero,zero_mul,zero_add]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem distance_criterion (s : S ⊆ m.shell h 0) (e : Envelope m h S T) :
    lengths S ↔ positionRelation T := by
  rw [←in_positions e.level e.prime e.stable]
  constructor
  · rw [criterion_lengths,criterion_lengths]
    exact fun v f => v fun _ w k => f _ w (inherited s e w k)
  rintro ⟨g,n,u⟩
  exact ⟨g,n,fun _ k => u _ (e.sub k)⟩

theorem narrow (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (d : ¬lengths S) (a : extra m h 0 S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
    (positionEquations S).height≤3 ∧ algebraicRates S ∧ finiteRates S := by
  obtain ⟨T,e,_⟩ := envelope s p u
  have v : ¬positionRelation T := fun b => d ((distance_criterion s e).mpr b)
  have j := (unrestricted_algebraic ((whole s e).mp a) e.prime e.persists e.closed v).1
  have k := e.relative
  rw [j,no_positions.mp v,Ideal.height_bot,zero_add] at k
  have g := le_antisymm (Freedom.bound p) k
  have l := e.bound
  rw [j,g,add_comm (6:ℕ∞)] at l
  have b := (rates_iff p).mp g
  exact ⟨g,(ENat.add_le_add_iff_right (by simp : (6:ℕ∞)≠⊤)).mp l,b,rates_finite s p b⟩

theorem free_lengths (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (d : ¬lengths S) :
    extra m h 0 S ↔ algebraicRates S := by
  refine ⟨fun a => (narrow s p u d a).2.2.1,?_⟩
  intro b
  have k := (rates_iff p).mpr b
  apply (prime s p u).mpr
  refine ⟨by rw [k];exact le_add_self,?_⟩
  intro _ j z
  have r := Tilt.rank s p z
  rw [j] at k
  have w := (add_le_add_left r 6).trans k.ge
  norm_num at w

#print axioms distance_criterion
#print axioms narrow
#print axioms free_lengths
end
end Three.RealPhase.Data.Shape
