module

public import LineSeries.Travel

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

lemma sum_range (f : ℕ→R) (n : ℕ) : sum f n = ∑ k∈range n, f k := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum_range_succ]

lemma plus_univ (v : Vec R) : plus4 v=∑ j,v j := by rw [Fin.sum_univ_four];rfl

lemma pull_eq (μ : Vec R) (E : Mesh R) (b : FieldRow R) (n : ℕ) (i : Label) :
    pull μ E b n i=∑ k∈range (n+1),accel μ (E k) (b (n-k)) i := by
  rw [pull,plus_univ]
  unfold accel
  rw [Finset.sum_comm (s:=range (n+1))]
  apply sum_congr rfl
  intro j _
  split
  next h => simp [h]
  next => simp only [sum_range,Finset.mul_sum,mul_assoc,diff]

def tensor (μ : Vec R) (E : Mesh R) (b : FieldRow R) (n : ℕ) :=
  ∑ k∈range (n+1), act μ (E k) (b (n-k))

lemma update_eq (s : Seed R) (E : Mesh R) (b : FieldRow R) (n : ℕ) :
    updateBody s E b n =
    (s.a * s.gain n) • (tensor s.μ E b n + s.drift n • b n) := by
  funext i
  simp only [updateBody,pull_eq,tensor,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul]
  rw [Finset.sum_apply]
  simp only [act_entry,Finset.sum_sub_distrib]

lemma metric_eq (s : Seed R) (B : Col → FieldRow R) (i j : Label) (n : ℕ) :
    metric s B i j n = ∑ k∈range (n+1),
      (diff (B .long k) i j * diff (B .long (n-k)) i j +
       diff (B .side k) i j * diff (B .side (n-k)) i j +
       s.w * (diff (B .top k) i j * diff (B .top (n-k)) i j)) := by
  simp only [metric,sqRow,sum_range,Finset.mul_sum,sum_add_distrib]

lemma triple_eq (U V W : Vec R) : triple U V W=bracket U V W := by
  rw [bracket_eq];rfl

lemma measure_eq (v : Tape R) (n : ℕ) :
    measure v n=volAt (v.body .long) (v.body .side) (v.body .top) n := by
  simp only [measure,sum_range,triple_eq,volAt,Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def compare [CommRing S] (f : R →+* S) : Link R S where
  ok x y := f x=y
  zero := map_zero f
  plus h g := by rw [map_add,h,g]
  minus h g := by rw [map_sub,h,g]
  times h g := by rw [map_mul,h,g]

def Seed.map [CommRing S] (s : Seed R) (f : R →+* S) : Seed S where
  X i := f (s.X i)
  U i := f (s.U i)
  V i := f (s.V i)
  μ i := f (s.μ i)
  cube i j := f (s.cube i j)
  sq i j := f (s.sq i j)
  a := f s.a
  w := f s.w
  gain i := f (s.gain i)
  drift i := f (s.drift i)
  slope n k := f (s.slope n k)

lemma map_output [CommRing S] (s : Seed R) (f : R →+* S) (n : ℕ) :
    f (output s n)=output (s.map f) n := by
  have h : Paired (compare f) s (s.map f) n := by constructor <;> intros <;> rfl
  exact h.row (Nat.sub_le _ _)

end LineSeries
