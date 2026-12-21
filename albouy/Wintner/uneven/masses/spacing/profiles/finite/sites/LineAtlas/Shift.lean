module

public import LineAtlas.Lift
public import LineGrid.Box

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open LineLanes

variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}
variable {l : LineLanes.Equation}

lemma mono_sum {K : Type} [CommRing K] (u v : K) {a b : ℕ} (i : a≤d) (j : b≤e) :
    mono u v (d+e) (a+b) = mono u v d a * mono u v e b := by
  unfold mono
  rw [show d+e-(a+b)=d-a+(e-b) by omega,pow_add,pow_add]
  ring

lemma entry_sum (p : Pair A x) (q : Pair A y) {i j : ℕ}
    (h : i%16≤d) (k : i/16≤e) (u : j%16+d≤15) (v : j/16+e≤12) :
    entry p q 15 12 (i+j) = entry p q d e i * entry p q (15-d) (12-e) j := by
  have a : (i+j)%16=i%16+j%16 := by omega
  have b : (i+j)/16=i/16+j/16 := by omega
  have r:=mono_sum p.a p.b h (show j%16≤15-d by omega)
  have s:=mono_sum q.a q.b k (show j/16≤12-e by omega)
  rw [show d+(15-d)=15 by omega] at r
  rw [show e+(12-e)=12 by omega] at s
  unfold entry
  rw [a,b,r,s]
  ring

lemma shifted (p : Pair A x) (q : Pair A y) {j : ℕ} (f : fits d e l=true)
    (u : j%16+d≤15) (v : j/16+e≤12) :
    value (entry p q 15 12) j l = result p q d e l * entry p q (15-d) (12-e) j := by
  induction l with
  | nil => simp [value,result]
  | cons t l ih =>
    obtain ⟨i,w⟩:=t
    obtain ⟨⟨a,b⟩,g⟩:=term_cut f
    rw [value,entry_sum p q a b u v,ih g]
    simp only [result,value,Nat.add_zero,zsmul_eq_mul]
    ring

lemma columns_zero [CharP (FieldAt A) 31] {G : Frame} {n : ℕ} (h : Near A G)
    (C : Certificate n l) (g : G.Good x y) (p : Pair A x) (q : Pair A y)
    (z : LineArea.test g.axes n=0) :
    ∀ j∈shifts n, value (entry p q 15 12) j l=0 := by
  intro j b
  obtain ⟨_,s⟩:=List.mem_filter.mp b
  have r : j%16+2*(n-5)≤15 ∧ j/16+(n-5)≤12 := by simpa using s
  rw [shifted p q C.2.1 r.1 r.2,joint h C g p q z,zero_mul]

end

end LineAtlas
