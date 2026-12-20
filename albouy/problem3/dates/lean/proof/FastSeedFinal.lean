import FastSeedTest

/-! Induction using the shorter tail both in its original frame and relative to the first observation. -/
namespace Three.FastSeed
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}

theorem empty (H : Region m S) (c : Fin 0 → ℝ) : Generic m S c := by
  refine ⟨fun _ => 1,fun _ => H.prime.one_notMem,?_⟩
  intro z _ _ I p v s _ _ _ f y t q _
  have e : t ∈ Sampled.times I s c := fun i => Fin.elim0 i
  rw [Subsingleton.elim q (Sampled.readings p v s c t)]
  exact y t e

theorem extend (H : Region m S) (u : m.Persists S) (j : Room S)
    (w : b 0 ≠ 0) (e : Generic m S (Fin.tail b)) (y : Generic m S (shift b)) :
    Generic m S b := by
  choose A k i using test H u j y (shorter H u j w e)
  refine ⟨A,k,?_⟩
  intro z v' q I p v s a l r
  have d : (p s,v s) ∈ S := r.symm ▸ v'
  have x := sample a (fun _ t => u a l t d) s b
  have o := Sampled.times_open (s:=s) (c:=b) a.op
  have cover := FastPivot.covers x o (fun k => i k z v' (q k) a l r)
  exact FastZone.promote x o cover (shorter H u j w e)

theorem generic (H : Region m S) (u : m.Persists S) (j : Room S)
    (b : Fin n → ℝ) (w : ∀ i, b i ≠ 0) (e : Function.Injective b) :
    Generic m S b := by
  induction n with
  | zero => exact empty H b
  | succ n ih =>
    refine extend H u j (w 0) (ih (Fin.tail b) (fun i => w i.succ) ?_)
      (ih (shift b) ?_ ?_)
    · exact fun _ _ h => Fin.succ_injective n (e h)
    · intro i
      exact sub_ne_zero.mpr (e.ne (Fin.succ_ne_zero i))
    · intro i j h
      exact Fin.succ_injective n (e (sub_left_inj.mp (show b i.succ - b 0 = b j.succ - b 0 from h)))

end
end Three.FastSeed
