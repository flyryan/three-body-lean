module

public import LineRecast.Basic

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LineSeries
variable {R S : Type}
variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]


lemma lift_pow (f : Link R S) {a b : R} {c d : S} (u : f.ok a c) (v : f.ok b d) (n : ℕ) :
    f.ok (repeatMul a b n) (repeatMul c d n) := by
  induction n with
  | zero=>exact u
  | succ _ h=>exact f.times h v

structure Along (f : Link R S) (a : Bench R) (b : Bench S) : Prop where
  unit : f.ok a.one b.one
  rate : f.ok a.rate b.rate
  raw : ∀ i j c, f.ok (a.raw i j c) (b.raw i j c)
  pitch : f.ok a.pitch b.pitch
  span : f.ok a.span b.span
  gain : f.ok a.gain b.gain
  tail : ∀ i, 3 ≤ i → f.ok (a.third i) (b.third i)

namespace Along

variable {f : Link R S} {a : Bench R} {b : Bench S} (w : Along f a b)

include w

lemma alpha : f.ok a.alpha b.alpha :=
  f.minus (f.times w.span (w.raw _ _ _)) (f.times w.rate w.pitch)

lemma axis (i j : ℕ) (c : Slot) : f.ok (a.axis i j c) (b.axis i j c) := by
  have v:=lift_pow f w.unit w.span (i+j-1)
  have l:=lift_pow f w.unit (w.raw 1 0 .third)
  have x : f.ok (if 3≤ i+j then a.gain else a.one)
      (if 3≤ i+j then b.gain else b.one) := by split <;> first | exact w.gain | exact w.unit
  have y:=f.times (f.times v (l j)) x
  unfold Bench.axis
  by_cases d:i+j=0
  · simp only [d,↓reduceIte]
    cases c
    · exact f.minus f.zero w.rate
    · exact f.zero
    · exact f.zero
  simp only [d,↓reduceIte]
  cases c
  · exact f.times (f.times (w.raw _ _ _) w.span) y
  · exact f.times (w.raw _ _ _) y
  · simp only [LineJet.triple]
    split
    · split
      · exact w.unit
      · split
        · exact f.minus f.zero (f.plus w.pitch w.pitch)
        · exact w.tail i (by omega)
    · exact f.times (f.times (f.times (w.raw _ _ _) v) (l _)) x

lemma inner (n : ℕ) (c : Slot) (j r s : ℕ) :
    f.ok (a.inner n c j r s) (b.inner n c j r s) := by
  induction j generalizing r s with
  | zero =>
    simp only [Bench.inner,Bench.depth]
    split <;> exact f.times (by first | exact w.gain | exact w.unit) (w.axis r s c)
  | succ j ih =>
    exact f.plus (f.plus (f.times w.alpha (ih _ _))
      (f.times (w.raw 1 0 .second) (ih _ _))) (ih _ _)

lemma outer (n j : ℕ) (c : Slot) (i r : ℕ) :
    f.ok (a.outer n j c i r) (b.outer n j c i r) := by
  induction i generalizing r with
  | zero=>exact w.inner _ _ _ _ _
  | succ _ ih=>exact f.plus (f.times w.pitch (ih _)) (ih _)

lemma output (i j : ℕ) (c : Slot) : f.ok (a.output i j c) (b.output i j c) := by
  have m (k : Slot):=w.outer (i+j) j k i 0
  have h:=f.minus (m .second) (f.times (w.raw 1 0 .second) (m .third))
  cases c
  · exact f.minus (f.minus (m .first) (f.times w.pitch h)) (f.times w.alpha (m .third))
  · exact h
  · exact m .third

set_option maxHeartbeats 800000 in
theorem value (i : ℕ) : f.ok (a.value i) (b.value i) := by
  unfold Bench.value fetch
  split
  · exact w.rate
  all_goals first | exact f.zero | exact w.output _ _ _

end Along

end

end LineRecast
