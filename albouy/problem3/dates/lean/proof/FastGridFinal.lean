import FastGridCompare
import FastGridSlice

/-! The observation comparison as an identity on an independent Cartesian product. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
open FastTerms


theorem Covers.extend {A B : Code n} {a b : ℝ} (y : Covers S I x)
    (e : ∀ t ∈ I, value (x t) A * a = value (x t) B * b)
    (z : Block n) (k : On S z) :
    value z A * a = value z B * b := by
  have f := y (A*C a - B*C b) (by
    intro t h
    rw [map_sub,map_mul,map_mul,literal,literal,e t h,sub_self]) z k
  rwa [map_sub,map_mul,map_mul,literal,literal,sub_eq_zero] at f

def Separate {n : ℕ} (S : Set Snapshot) (F G : Code (n+1)) :=
  ∀ z ∈ S, ∀ p q : Block n, On S p → On S q →
    value (Fin.cons z p) F * value (Fin.cons z q) G =
    value (Fin.cons z p) G * value (Fin.cons z q) F

/-- Arbitrary independent states may now replace the entire shorter list.
The quantifiers include zeros of either cross-multiplied denominator. -/
theorem separate (B : FastFlow.Window m S) (e : ∀ z ∈ S, m.Valid z)
    (w : b 0 ≠ 0) (h : Pair m b F P) (k : Pair m b G Q)
    (i : drift S d F G P Q) (o : l < r)
    (u : Runs m S (Fin.tail b) (Ioo l r) x) (y : Full S (Ioo l r) x) :
    Separate S F G := by
  intro z hz p q bp bq
  let f := pin z F
  let g := pin z G
  have eq (s) (hs : s ∈ Ioo l r) (t) (ht : t ∈ Ioo l r) :
      value (x s) f * value (x t) g = value (x s) g * value (x t) f := by
    simp only [f,g,pin_read]
    exact compare B e w h k i o u y z hz s hs t ht
  have eq' (s) (hs : s ∈ Ioo l r) : value (x s) f * value q g = value (x s) g * value q f := by
    rw [mul_comm,mul_comm (value (x s) g)]
    exact y.covers.extend (fun t ht => by
      rw [mul_comm,mul_comm (value (x t) f)]
      exact eq s hs t ht) q bq
  simpa only [f,g,pin_read] using y.covers.extend eq' p bp

end
end Three.FastGrid
