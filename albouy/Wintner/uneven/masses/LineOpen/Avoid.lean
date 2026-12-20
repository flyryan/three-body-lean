module

public import LineOpen.Readings

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

open MvPolynomial

abbrev Equation := MvPolynomial (Fin 3) ℚ

/-- One polynomial for all possible ordered speed gaps and all values of
the remaining physical data. -/
theorem ordered_test :
    ∃ P : Equation, P≠0 ∧ ∀ r : Specimen, aeval (ratios r.m) P=0 :=
  RealPatch.uniform (fun r : Specimen=>ratios r.m) Specimen.finite
    (fun _ h=>Specimen.no_free h)

def Safe (m : Vec ℝ) :=
  Function.Injective m ∧
    ∀ (π : Equiv.Perm Label) (r : Specimen), ratios r.m≠ratios (m ∘ π)

structure Exceptional where
  m : Vec ℝ
  pos : ∀ i,0<m i
  bad : ¬Safe m

namespace Exceptional

def readings : Set (Exceptional→ℝ) :=
  Set.range (fun i j=>j.m i) ∪ Set.range (fun i j=>√(j.m i))

lemma finite : readings.Finite := (finite_range _).union (finite_range _)

lemma permuted {W : Window Exceptional} {μ : Vec ℝ} (z : Vals W m μ)
    (p : ∀ i,0<μ i) (fr : LinePack.FreeRatios μ) (π : Equiv.Perm Label) :
    ∀ᶠ j in W.along.toFilter, ∀ r : Specimen, ratios r.m≠ratios (j.m ∘ π) := by
  obtain ⟨P,hP,r⟩:=ordered_test
  have h : AlgebraicIndependent ℚ (ratios (μ ∘ π)) := fr.perm p π
  have t : aeval (ratios (μ ∘ π)) P ≠ 0 :=
    fun e=>hP (algebraicIndependent_iff.mp h P e)
  have v : Vals W (fun j=>j.m ∘ π) (μ ∘ π) := fun i=>z (π i)
  have s := Window.sends.test (x:=fun j : Exceptional=>ratios (j.m ∘ π)) (y:=ratios (μ ∘ π)) v.ratios_at P
  filter_upwards [nonzero s t] with j hj
  intro a e
  exact hj (e ▸ r a)

lemma no_free {W : Window Exceptional} (h : ∀ f∈readings, W.present f)
    (u : Fin 3→ℝ) (q : ∀ i,W.sends (fun j=>ratios j.m i) (u i))
    (w : AlgebraicIndependent ℚ u) : False := by
  obtain ⟨μ,z⟩:=sample_masses m (W:=W) (fun f e=>h f (.inl e))
  have p (i) : 0<μ i := (z i).positive (h _ (.inr ⟨i,rfl⟩)) (fun j=>j.pos i)
  have fr := z.transfer q w
  have inj := fr.different (p 0)
  have diff (i k : Label) : ∀ᶠ j in W.along.toFilter,j.m i=j.m k → i=k := by
    by_cases e : i=k
    · exact Eventually.of_forall (fun _ _=>e)
    have r : ∀ᶠ j in W.along.toFilter, j.m i≠j.m k :=
      Ultrafilter.eventually_not.mpr (fun h=>e (inj (((z i).eq (z k)).mpr h)))
    exact r.mono fun _ a b=> (a b).elim
  have a := eventually_all.mpr (fun i=>eventually_all.mpr (diff i))
  have b := eventually_all.mpr (permuted z p fr)
  obtain ⟨j,r,s⟩:=(a.and b).exists
  exact j.bad ⟨fun {i k}=>r i k,s⟩

end Exceptional

/-- The ordering can depend on the solution. Only the original three
ratios are observed. The same polynomial works for every labeling. -/
theorem avoid : ∃ P : Equation, P≠0 ∧ ∀ (m : Vec ℝ), (∀ i,0<m i) →
    aeval (ratios m) P ≠ 0 → Safe m := by
  obtain ⟨P,h,g⟩:=RealPatch.uniform (fun r : Exceptional=>ratios r.m)
    Exceptional.finite (fun _ h=>Exceptional.no_free h)
  exact ⟨P,h,fun m p v=>Classical.byContradiction fun e=>v (g ⟨m,p,e⟩)⟩

end LineOpen
