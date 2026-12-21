module

public import LineFold.Transfer

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {s b : Start ℝ} {x y : Start F}

lemma pivot (m : Moves (reduce A) s x) : Red A (s.pivot Int.cast) (x.pivot Int.cast) :=
  Red.sub (Red.mul (red_int 24) (Red.sub (m.raw 0 1 .third) m.rate))
    (Red.mul (red_int 94) (m.raw 1 0 .second))

lemma tilted (m : Moves (reduce A) s x) (v : x.pivot Int.cast≠0) :
    Red A (tilt s) (tilt x) :=
  Red.div (Red.sub (Red.mul (red_int 35) (m.raw 2 0 .second))
    (Red.mul (red_int 24) (Red.add (m.raw 1 0 .first) (m.raw 1 1 .third))))
    (pivot m) v

lemma away (h : FitsAll s) (m : Moves (reduce A) s x)
    (v : x.pivot Int.cast≠0) (e : rejects (remote x)) : False :=
  contradiction (A:=A) (b:=remote x) (h.remote_eq (red_ne (pivot m) v))
    ⟨Red.one,m.rate,m.raw,tilted m v,Red.one,m.raw 1 0 .third,fun i _=>m.raw i 0 .third⟩ e

lemma adjusted {p : ℝ} {t : F} {q : ℕ→ℝ} {d : ℕ→F}
    (m : Moves (reduce A) b y) (r : Red A p t) (w : ∀ i,Red A (q i) (d i))
    (u : y.P≠0) (a : d 2≠0) (i : ℕ) : Red A (adjust b p q i) (adjust y t d i) :=
  Red.div (Red.add (m.raw i 0 .third)
    (Red.mul (w i) (Red.div (Red.sub
      (Red.mul (Red.neg (Red.add r r)) (m.raw 1 0 .third)) (m.raw 2 0 .third)) (w 2) a)))
      (m.raw 1 0 .third) u

lemma beside {e : ℝ} {q : ℕ→ℝ} {d : ℕ→F}
    (h : FitsAll s) (m : Moves (reduce A) s x) (n : Moves (reduce A) b y)
    (c : Secant s b e q) (w : ∀ i,Red A (q i) (d i)) (v : x.pivot Int.cast≠0)
    (u : y.P≠0) (a : d 2≠0) (k : rejects (near x y d)) : False :=
  contradiction (A:=A) (b:=near x y d) (near_eq h (red_ne (pivot m) v)
    (red_ne (n.raw 1 0 .third) u) (red_ne (w 2) a) c)
    ⟨Red.one,m.rate,m.raw,tilted m v,Red.one,Red.one,
      fun i _=>adjusted n (tilted m v) w u a i⟩ k

end

end LineFold
