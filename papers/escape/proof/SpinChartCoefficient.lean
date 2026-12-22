import SpinChartRoots

/-! Control of the local coefficient ring including all roots. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


lemma rates_above [CharZero F] {i : Fin 3} (r : AtRoot R ρ i)
    (l : Law δ) (p : Branch.Parameter S t) (e : t*t=ι (ρ i))
    (m : ∀ x∈cover R ρ, ι x∈S)
    (k : R≤tested ι g S (t^4) l) :
    ∀ x∈cover R ρ, δ (point ι g x)∈target g S := by
  have h : cover R ρ≤(kept (target g S) l).comap (point ι g) := by
    apply Branch.join_le
    · intro x a
      exact ⟨old g (m _ (Branch.base _ _ a)),lower l (S.pow_mem p.mem 4) (k a)⟩
    · intro j _
      have z := m _ (cover_root R ρ j)
      refine ⟨old g z,?_⟩
      by_cases a : j=i
      · subst j
        exact lower l z (root_rate l (r.ne i) e p (k (r.sq i)))
      · have u := m _ (r.inv_root j a)
        rw [map_inv₀] at u
        exact lower l (S.pow_mem p.mem 4) (unit_test l p.half (r.ne j) z u (k (r.sq j)))
  exact fun _ w => (h w).2

lemma further_rates (l : Law δ) (j : q∈T) (e : t*t=ι q)
    (k : ∀ x∈T, δ (point ι g x)∈target g (Branch.further j e))
    (h : Multiple (target g (Branch.further j e)) (pos g t) (δ (pos g t))) :
    ∀ x∈Branch.further j e, δ (pos g x)∈target g (Branch.further j e) := by
  let A := target g (Branch.further j e)
  have a : pos g t∈A := old _ (LogPole.adjoined _)
  obtain ⟨x,v,z⟩ := h
  have p : Branch.further j e≤(kept A l).comap (pos g) := by
    apply root_le
    · rintro _ ⟨y,b,rfl⟩
      exact ⟨old _ (Branch.lift_old j e b),k _ b⟩
    · exact ⟨a,by rw [z];exact A.mul_mem a v⟩
  exact fun _ u => (p u).2

end
end Three.Charted
