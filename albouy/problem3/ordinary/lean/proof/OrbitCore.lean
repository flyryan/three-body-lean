import Components

/-! Removing one transverse symmetry. The core is the largest ideal
inside a prime which is stable under the chosen infinitesimal symmetry.
In characteristic zero it remains prime. -/
namespace Three
noncomputable section

variable {A : Type*} [CommRing A] {D X : A → A} {P J : Ideal A}

def Maintains (X : A → A) (P : Ideal A) := ∀ f∈P, X f∈P

namespace Symmetry

lemma add_iter (d : Law D) (n : ℕ) (p q) :
    D^[n] (p+q)=D^[n] p+D^[n] q := by
  induction n with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply',h,d.add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

def core (d : Law D) (P : Ideal A) : Ideal A where
  carrier := {x | ∀ n : ℕ, D^[n] x∈P}
  zero_mem' := fun n => by rw [Function.iterate_fixed d.zero];exact P.zero_mem
  add_mem' := fun {p q} h k n => by rw [add_iter d];exact P.add_mem (h n) (k n)
  smul_mem' := by
    intro a f h n
    change D^[n] (a*f)∈P
    induction n generalizing a f with
    | zero => exact P.mul_mem_left a (h 0)
    | succ n ih =>
      rw [Function.iterate_succ_apply,prodD d,add_iter d]
      exact P.add_mem (@ih _ f h) (@ih a (D f) fun k => h (k+1))

lemma core_le (d : Law D) (P : Ideal A) : core d P≤P := fun _ h => h 0
lemma core_stable (d : Law D) (P : Ideal A) : Maintains D (core d P) :=
  fun _ h n => h (n+1)
lemma core_mono (d : Law D) (h : J≤P) : core d J≤core d P :=
  fun _ hx n => h (hx n)
lemma maximal (d : Law D) (h : J≤P) (s : Maintains D J) : J≤core d P := by
  intro f hf n
  apply h
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply'];exact s _ ih
lemma core_fixed (d : Law D) {x} (fix : D x=0) (h : x∈P) : x∈core d P := by
  intro n
  cases n with
  | zero => exact h
  | succ n =>
    rw [Function.iterate_succ_apply,fix,Function.iterate_fixed d.zero]
    exact P.zero_mem

theorem core_prime {R : Type*} [Field R] [CharZero R] (c : R →+* A)
    (d : Law D) (p : P.IsPrime) : (core d P).IsPrime := by
  let := p
  obtain ⟨I,i,k⟩ := Ideal.exists_minimalPrimes_le (core_le d P)
  have s : Maintains D I := stable_prime c d (core_stable d P) i
  have eq := le_antisymm (maximal d k s) i.1.2
  exact eq ▸ i.1.1

lemma preserve (d : Law D) (h : Maintains X P)
    {c : A} (symm : ∀ a, D (X a)=X (D a)+c*X a) : Maintains X (core d P) := by
  suffices ∀ (n : ℕ) (a f : A), f∈core d P → D^[n] (a*X f)∈P from
    fun f hf n => by simpa only [one_mul] using this n 1 f hf
  intro n
  induction n with
  | zero => exact fun a f hf => P.mul_mem_left a (h f (core_le d P hf))
  | succ n ih =>
    intro a f hf
    rw [Function.iterate_succ_apply,prodD d,symm,mul_add,←mul_assoc a c,
      add_iter d,add_iter d]
    exact P.add_mem (ih _ f hf) (P.add_mem (ih _ _ (core_stable d P _ hf)) (ih _ f hf))

def Agrees (S : Subring A) (P J : Ideal A) := ∀ x∈S, x∈P → x∈J

lemma agrees_core (d : Law D) {S : Subring A} (h : Agrees S P J)
    (closed : ∀ x∈S, D x∈S) : Agrees S (core d P) (core d J) := by
  intro x hx k n
  apply h _ _ (k n)
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply'];exact closed _ ih

lemma proper_core (d : Law D) {f} (a : f∈P) (b : D f∉P) : core d P<P :=
  lt_of_le_not_ge (core_le d P) (fun e => b ((show f∈core d P from e a) 1))

end Symmetry
end
end Three
