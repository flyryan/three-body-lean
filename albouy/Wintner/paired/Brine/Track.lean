module

public import Horizon.Known

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
/-- Positions expand in powers of the inverse cube root of time.
One logarithm costs three powers. -/
def Bound (p : Deck) (n : ℕ) : Prop := ∀ i≤n, 3*(p i).natDegree ≤ i

def Track (n : ℕ) (f : ℝ → ℝ) := ∃ p, Fits f p n ∧ Bound p n

def All (f : ℝ → ℝ) := ∀ n, Track n f

def Read (f : ℝ → ℝ) (A : ps) := ∀ n, ∃ p, Fits f p n ∧ Bound p n ∧
    ∀ k,3*k≤n → (p (3*k)).coeff k = atₚ k A

lemma Track.ready (r : Track n f) : Ready n f := by
  obtain ⟨p,a,_⟩:=r
  exact ⟨p,a⟩

lemma Track.down (r : Track n f) (k : m≤n) : Track m f := by
  obtain ⟨p,a,b⟩:=r
  exact ⟨p,a.down k,fun i u=>b i (u.trans k)⟩

lemma const_fit (n : ℕ) (a : ℝ) :
    Fits (fun _=>a) (fun i=>if i=0 then C a else 0) n := by
  let p : Deck := fun i=>if i=0 then C a else 0
  have q (t : ℝ) : cut p n t = a := by
    rw [cut,sum_eq_single_of_mem 0 (by simp)]
    · simp [p]
    · intro i _ e
      simp [p,e]
  refine ⟨fun i _=>?_,?_⟩
  · split <;> simp
  change Tiny n (fun t=>a-cut p n t)
  simp [Tiny,q]

lemma track_const (n : ℕ) (a : ℝ) : Track n (fun _=>a) :=
  ⟨_,const_fit n a,fun i _=>by split <;> simp⟩

lemma Track.change (r : Track n f) (e : Tiny n (fun t=>g t-f t)) : Track n g := by
  obtain ⟨_,a,b⟩:=r
  exact ⟨_,a.change e,b⟩

lemma track_zero (h : Tendsto f atTop (𝓝 a)) : Track 0 f :=
  (track_const 0 a).change (by simpa [Tiny] using h.sub_const a)

lemma Track.congr (r : Track n f) (e : f =ᶠ[atTop] g) : Track n g := by
  refine r.change ((show Tiny n (fun _=>0) by simp [Tiny]).congr ?_)
  filter_upwards [e] with t a
  simp [a]

end Brine
