import FixedPlanes

/-! Primeness and algebraicity may be tested entirely in ordinary
Cartesian variables on a given physical energy surface. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

lemma prime_lift (a : ∀ r∈S, m.Valid r) (e : ∀ r∈S, m.energy r.1 r.2=h)
    (p : (cartEquations S).IsPrime) : (equationsOf S).IsPrime := by
  have v : S.Nonempty := by
    by_contra u
    exact p.one_notMem (fun r k => (u ⟨r,k⟩).elim)
  obtain ⟨r,k⟩ := v
  have n (i : Edge) : (sumAlgEquiv ℝ Idx Idx).symm (C (RealPhase.square i))∉cartEquations S := by
    intro u
    have w := u _ k
    rw [←read_cart (a r k),RingHom.comp_apply,cart_square,map_pow] at w
    exact pow_ne_zero _ (regular_root r i) w
  obtain ⟨P,q,b,g⟩ := lift_regular p (cart_comap a).ge n
  have l : P≤equationsOf S := by
    rintro f t _ ⟨s,j,rfl⟩
    have w := energy_lift (I:=P) (b ((fixed_H a).mpr e)) (a s j) (e s j) (by
      rw [g];exact fun _ y => y s j)
    exact w t
  rwa [le_antisymm b l]

theorem same_prime (s : S ⊆ m.shell h ℓ) :
    (cartEquations S).IsPrime ↔ (equationsOf S).IsPrime := by
  have a : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  refine ⟨prime_lift a (h:=h) (fun _ k => (s k).2.1),?_⟩
  intro p
  rw [cart_comap a]
  infer_instance

lemma physical_closed (s : S ⊆ m.shell h ℓ) (e : m.algebraicOnEnergy h S) :
    Zeros (equationsOf S)=relative '' S := by
  have a : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  obtain ⟨n,f,g⟩ := e
  apply Frame.exact_locus a
  intro r k
  refine ⟨fun v => (g _ k).mpr ?_,fun u _ t => t _ (Set.mem_image_of_mem _ u)⟩
  have z := (Frame.level_zero k).mp ((level_below s).trans v)
  refine ⟨z.2.1,?_⟩
  intro i
  have q : f i∈cartEquations S := fun w t => ((g w (a w t)).mp t).2 i
  rw [cart_comap a] at q
  rw [←read_cart k]
  exact v q

theorem same_locus (s : S ⊆ m.shell h ℓ) :
    m.algebraicOnEnergy h S ↔ Zeros (equationsOf S)=relative '' S :=
  ⟨physical_closed s,exact_on_energy (fun _ t => (s t).1) (fun _ t => (s t).2.1)⟩

#print axioms same_prime
#print axioms same_locus
end
end Three.RealPhase.Data
