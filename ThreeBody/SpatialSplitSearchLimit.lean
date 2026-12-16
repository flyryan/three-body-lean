module

public import ThreeBody.SpatialSplitSearchExamples

/-! # A split-specific cost bound before any query -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

def bits (n : ℕ) := if n=0 then 0 else n.log2+1

def limit (n : ℕ) := 1+bits (pivot n-1)+bits (n/2-pivot n)

lemma bits_spec (n : ℕ) : n<2^bits n := by
  unfold bits
  split
  next h => simp [h]
  exact Nat.lt_log2_self

lemma short_trace (F : ℕ → Bool) (fuel lo hi B : ℕ) (h : hi-lo<2^B) :
    (scan F fuel lo hi).trace.length≤B := by
  induction B generalizing lo hi fuel with
  | zero =>
    rw [pow_zero] at h
    have hu : ¬lo<hi := by omega
    cases fuel <;> simp [scan,hu]
  | succ B ih =>
    rw [pow_succ] at h
    cases fuel with
    | zero => simp [scan]
    | succ fuel =>
      rw [scan]
      split
      next he =>
        simp only [List.length_cons]
        apply Nat.succ_le_succ
        split
        · exact ih fuel ((lo+hi)/2+1) hi (by omega)
        exact ih fuel lo ((lo+hi)/2) (by omega)
      exact Nat.zero_le _

lemma trace_from_start (F : ℕ → Bool) (fuel hi : ℕ) :
    (scan F fuel 0 hi).trace.length≤bits hi := by
  apply short_trace
  rw [Nat.sub_zero]
  exact bits_spec hi

lemma trace_total (p : ℕ) (center : Bool) (a b : Run) (L R : ℕ)
    (hl : a.trace.length≤L) (hr : b.trace.length≤R) :
    (combine p center a b).trace.length≤1+L+R := by
  simp only [combine,List.length_cons,List.length_append,List.length_map]
  omega

lemma tighter (F : ℕ → Bool) (n : ℕ) :
    (search F n).trace.length≤limit n :=
  trace_total (pivot n) (F (pivot n)) (leftRun F n) (rightRun F n)
    (bits (pivot n-1)) (bits (n/2-pivot n))
    (trace_from_start (leftTest F n) n.log2 (pivot n-1))
    (trace_from_start (rightTest F n) n.log2 (n/2-pivot n))

lemma bits_bound {n k : ℕ} (hn : n≠0) (hk : 2^k≤n ∧ n<2^(k+1)) :
    bits n=k+1 := by
  rw [bits,ite_eq_right hn,(Nat.log2_eq_iff hn).mpr hk]

lemma limit_at {n p l r b c : ℕ} (hp : pivot n=p) (hl : p-1=l) (hr : n/2-p=r)
    (hb : bits l=b) (hc : bits r=c) : limit n=1+b+c := by
  rw [limit,hp,hl,hr,hb,hc]

theorem million_limit : limit 1000000=34 :=
  limit_at (n:=1000000) (p:=486179) (l:=486178) (r:=13821) (b:=19) (c:=14)
    (by decide +kernel) (by decide) (by decide)
    (bits_bound (n:=486178) (k:=18) (by decide) (by decide))
    (bits_bound (n:=13821) (k:=13) (by decide) (by decide))

lemma calls_at {n b : ℕ} (hb : limit n=b) (a : ℚ) : (solve a n).trace.length≤b :=
  (tighter (query a n) n).trans (le_of_eq hb)

theorem at_most_thirty_four (a : ℚ) : (solve a 1000000).trace.length≤34 :=
  calls_at (n:=1000000) (b:=34) million_limit a

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
