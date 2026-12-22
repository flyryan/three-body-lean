import IsoDegreesFinal

/-! Polynomial observables whose first n derivatives vanish at the initial state. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


lemma product (l : Law D) (P : Ideal A) (i : ℕ) (a f : A)
    (h : ∀ j ≤ i, D^[j] f∈P) : D^[i] (a*f)∈P := by
  induction i generalizing a f with
  | zero => exact P.mul_mem_left _ (h 0 le_rfl)
  | succ i ih =>
    rw [Function.iterate_succ_apply,prodD l,add_iter l]
    exact P.add_mem (ih _ _ (fun j k=>h j (Nat.le.step k)))
      (ih a (D f) (fun j k=>by rw [←Function.iterate_succ_apply];exact h _ (Nat.succ_le_succ k)))

def order (l : Law D) (P : Ideal A) (n : ℕ) : Ideal A where
  carrier := {f | ∀ i≤n,D^[i] f∈P}
  zero_mem' := fun i _=>by rw [Function.iterate_fixed l.zero];exact P.zero_mem
  add_mem' := fun {x y} a b i k=>by rw [add_iter l];exact P.add_mem (a _ k) (b _ k)
  smul_mem' := by
    intro a f h i k
    rw [smul_eq_mul]
    exact product l P i a f (fun j b=>h j (b.trans k))

variable {l : Law D}

lemma now (a : x∈order l P n) : x∈P := a 0 (Nat.zero_le _)

lemma before (a : x∈order l P (n+1)) : x∈order l P n :=
  fun j i=>a j (Nat.le.step i)

lemma increment : x∈order l P (n+1) ↔ x∈P ∧ D x∈order l P n := by
  constructor
  · exact fun a=>⟨now a,fun j i=>a (j+1) (Nat.succ_le_succ i)⟩
  rintro ⟨h,b⟩ (_|j) i
  · exact h
  exact b j (Nat.le_of_succ_le_succ i)

lemma cancel (p : P.IsPrime) (a : x∉P) (c : x*y∈order l P n) : y∈order l P n := by
  induction n generalizing y with
  | zero =>
    have b := (p.mem_or_mem (now c)).resolve_left a
    intro j h
    rw [Nat.eq_zero_of_le_zero h]
    exact b
  | succ n ih =>
    have k := ih (before c)
    refine increment.mpr ⟨now k,ih ?_⟩
    have u:=(increment.mp c).2
    rw [prodD l] at u
    simpa only [add_sub_cancel_left] using (order l P n).sub_mem u ((order l P n).mul_mem_left (D x) k)

end
end Three.IsoJets
