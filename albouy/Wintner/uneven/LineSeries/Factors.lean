module

public import LineSeries.Square

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

lemma has_factor {r : R} {U : Vec R} (p : ∀ i, r ∣ U i) : ∃ V : Vec R, U=r • V := by
  choose v hv using p
  exact ⟨v,funext hv⟩

lemma split_power {a : R} {U V W : Vec R} {l : ℕ}
    (h : l≤m+n+k)
    (x : ∀ i, a^m ∣ U i) (y : ∀ i, a^n ∣ V i) (z : ∀ i, a^k ∣ W i) :
    a^l ∣ bracket U V W := by
  obtain ⟨U,rfl⟩:=has_factor x
  obtain ⟨V,rfl⟩:=has_factor y
  obtain ⟨W,rfl⟩:=has_factor z
  rw [bracket_scale₁,bracket_scale₂,bracket_scale₃,←mul_assoc,←mul_assoc,
    ←pow_add,←pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow a h) _

lemma body_low (d : Seed R) (c : Col) (n k : ℕ) (h : k≤n+1) (g : 2≤k) (i : Label) :
    d.a ∣ (run d n).body c k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [run,advance,grow]
    split
    next h => exact ih h
    next => exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

def lower (k : ℕ) : ℕ := if 2≤k then 1 else 0

theorem simple (d : Seed R) (h : 4≤n) : d.a ∣ output d n := by
  have g (c : Col) (k : ℕ) (u : k≤n) (i : Label) :
      d.a^lower k ∣ (run d (n-1)).body c k i := by
    unfold lower
    split
    next hk => rw [pow_one];exact body_low d c _ _ (by omega) hk i
    next => simp
  rw [output,measure_eq,volAt]
  apply Finset.dvd_sum
  intro s hs
  apply Finset.dvd_sum
  intro t ht
  rw [Finset.mem_antidiagonal] at hs ht
  have v : 1≤lower s.1+lower t.1+lower t.2 := by
    unfold lower
    split_ifs <;> omega
  simpa only [pow_one] using split_power v (g .long s.1 (by omega))
    (g .side t.1 (by omega)) (g .top t.2 (by omega))

def extra (c : Col) (n : ℕ) : ℕ :=
  if n%2=offset c then (if 2≤n then 2 else 0) else 1

lemma Dense.extra_factor {a : R} {V : Vec R} (h : Dense a c n V) (i : Label) : a^extra c n ∣ V i := by
  unfold extra
  split
  next u =>
    split
    next v => exact h.2.2 v u i
    next => simp
  next u => rw [pow_one];exact h.2.1 u i

theorem double (z : d.U=0) (h : 4≤n) (r : n%2=0) : d.a^2 ∣ output d n := by
  have g (c : Col) (k : ℕ) (u : k≤n) :=
    ((full_parity z (n-1)).body c k (by omega)).extra_factor
  rw [output,measure_eq,volAt]
  apply Finset.dvd_sum
  intro s hs
  apply Finset.dvd_sum
  intro t ht
  rw [Finset.mem_antidiagonal] at hs ht
  have v : 2≤extra .long s.1+extra .side t.1+extra .top t.2 := by
    have eq (c : Col) (k : ℕ) :
        (extra c k=1 ∧ k%2≠offset c) ∨ (extra c k=2) ∨
          (extra c k=0 ∧ k<2 ∧ k%2=offset c) := by
      unfold extra
      split
      next e =>
        split
        · exact Or.inr (Or.inl rfl)
        next z => exact Or.inr (Or.inr ⟨rfl,lt_of_not_ge z,e⟩)
      next e => exact Or.inl ⟨rfl,e⟩
    have u:=eq .long s.1
    have b:=eq .side t.1
    have y:=eq .top t.2
    simp only [offset] at u b y
    omega
  exact split_power v (g .long s.1 (by omega)) (g .side t.1 (by omega)) (g .top t.2 (by omega))

end LineSeries
