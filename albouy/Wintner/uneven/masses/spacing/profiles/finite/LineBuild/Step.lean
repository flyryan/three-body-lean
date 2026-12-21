module

public import LineBuild.Inverse

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]


def update (b : Bank A) (s t : A) (x a : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun
    | 0 => s
    | 1 => t
    | n+2 => b.unit (2*(n+1)*(n+2))*
        ((2-((n+1:ℕ):A)*(((n+1:ℕ):A)-1))*coeff (n+1) x+2*coeff (n+1) a)

variable {x x' a a' : A⟦X⟧} {s t : A}

lemma seed_update (b : Bank A) : Seed (update b s t x a) s t := by
  simp [Seed,update]

lemma next_update (b : Bank A) {n : ℕ} (h : 0 < n) :
    coeff (n+1) (update b s t x a)=b.unit (2*n*(n+1))*
      ((2-n*((n:A)-1))*coeff n x+2*coeff n a) := by
  cases n with
  | zero => omega
  | succ n => rw [update,coeff_mk]

lemma step_iff (b : Bank A) : update b s t x a=x ↔ Seed x s t ∧ Advance x a := by
  have m (n : ℕ) (h : 0 < n) :
      ((2*n*(n+1):ℕ):A) * coeff (n+1) (update b s t x a) =
      (2-n*((n:A)-1))*coeff n x+2*coeff n a := by
    rw [next_update b h,←mul_assoc,b.cancel _ (by exact Nat.mul_pos (Nat.mul_pos (by decide) h) (by omega)),one_mul]
  constructor
  · intro z
    refine ⟨z ▸ (seed_update b : Seed (update b s t x a) s t),?_⟩
    intro n h
    have o:=m n h
    rw [z] at o
    push_cast at o
    exact o
  · rintro ⟨l,g⟩
    apply PowerSeries.ext
    intro i
    rcases i with _|n
    · exact (seed_update b).1.trans l.1.symm
    rcases n.eq_zero_or_pos with p|p
    · rw [p];exact (seed_update b).2.trans l.2.symm
    apply b.mul_ext (2*n*(n+1)) (by exact Nat.mul_pos (Nat.mul_pos (by decide) p) (by omega))
    rw [m n p,←g n p]
    push_cast
    rfl

lemma common_update (b : Bank A) {n : ℕ} (m : Agree n x x') (f : Agree n a a') :
    Agree (n+1) (update b s t x a) (update b s t x' a') := by
  intro i hi
  rcases i with _|k
  · exact (seed_update b).1.trans (seed_update b).1.symm
  rcases k.eq_zero_or_pos with p|p
  · rw [p];exact (seed_update b).2.trans (seed_update b).2.symm
  rw [next_update b p,next_update b p,m k (by omega),f k (by omega)]

end

end LineBuild
