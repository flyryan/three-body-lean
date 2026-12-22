import BranchAbove

/-! Move denominators through extensions and through the change of parameter. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


lemma over {m : ℕ} (e : Multiple T u (v^m)) (w : S≤T)
    (h : LogPole.Clears S u x) : LogPole.Clears T v x := by
  obtain ⟨n,h⟩ := h
  obtain ⟨b,k,q⟩ := e
  refine ⟨m*n,?_⟩
  rw [pow_mul,q,mul_pow,mul_right_comm]
  exact T.mul_mem (w h) (T.pow_mem k n)

lemma over_root (b : S≤T) (k : t*t=u) (h : LogPole.Clears S u x) :
    LogPole.Clears T t x :=
  over (m:=2) ⟨1,T.one_mem,by rw [pow_two,k,mul_one]⟩ b h

lemma Parameter.across {K : Type*} [Field K] (p : Parameter S u) (φ : E →+* K) :
    Parameter (S.map φ) (φ u) := by
  let _ := p.fin
  exact ⟨LogPole.across φ p.mem,(map_ne_zero_iff _ φ.injective).mpr p.ne,
    fun h => p.missing (reflect φ.injective (by rw [map_inv₀];exact h)),
    by simpa only [map_inv₀,map_ofNat] using LogPole.across φ p.half,
    reduced_map φ.injective p.red,LogPole.noetherian φ S⟩

lemma span_denominators [CharZero E] {ρ : Fin 3 → E} (h : generated B ρ)
    (f : FieldInside B) (s : Indep B ρ) (a : u∈T)
    (k : ∀ x∈B, LogPole.Clears T u x) (l : ∀ i, LogPole.Clears T u (ρ i)) :
    ∀ x, LogPole.Clears T u x := by
  have p : tower s≤cleared T a := tower_le s (fun x j => k x j) (l 0) (l 1) (l 2)
  exact fun x => p (h.span f s x)

lemma Parameter.cover [CharZero E] {ρ : Fin 3 → E} (h : generated B ρ)
    (f : FieldInside B) (s : Indep B ρ) (a : Parameter T u)
    (k : ∀ x∈B, LogPole.Clears T u x) (l : ∀ i, ρ i∈T) :
    ∀ x, LogPole.Clears T u x :=
  span_denominators h f s a.mem k (fun i => immediate (l i))

end
end Three.Branch
