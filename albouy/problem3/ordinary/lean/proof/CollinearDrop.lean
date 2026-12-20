import CollinearRows

/-! Drop the four velocity rows one at a time while retaining all position equations. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {r : Snapshot} {i : Fin 3} {u v : Idx} {P : Ideal Phase}

open MvPolynomial Symmetry


lemma drop (p : P.IsPrime) (a : Xcol i∉P) (k : Finset Idx) (w : k⊆free i)
    (b : ∀ j∈k, row i j∈P) :
    (projection P).height+k.card≤P.height := by
  induction k using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,add_zero]
    exact Tilt.height p
  | @insert j k n ih =>
    have f : j∈free i := w (Finset.mem_insert_self _ _)
    have c : slideOne j (row i j)∉P := by rw [Collinear.coeff f,ite_eq_left rfl];exact a
    let Q := core (rule j) P
    have g : Q<P := proper_core (rule j) (b _ (Finset.mem_insert_self _ _)) c
    have t : Q.IsPrime := core_prime sc (rule j) p
    have e : projection P≤projection Q := fun d x => core_fixed (rule j) (fix j (pos d)) x
    have l (u) (y : u∈k) : row i u∈Q := by
      have h : u≠j := fun a => n (a ▸ y)
      exact core_fixed (rule j) (by rw [Collinear.coeff f,ite_eq_right h])
        (b _ (Finset.mem_insert_of_mem y))
    have v := ih t (fun v => a (g.le v))
      (fun _ m => w (Finset.mem_insert_of_mem m)) l
    have o := le_trans (add_le_add_left (Ideal.height_mono e) _) v
    rw [Finset.card_insert_of_notMem n,Nat.cast_add,Nat.cast_one,←add_assoc]
    exact (add_le_add_left o 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime g)

end
end Three.Collinear
