module

public import LineEven.Moments

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 shape31 right31 shape_at right_at)

def q0 (m : List4 K31) := high (mom m (shape31 0) 1)
def q1 (m : List4 K31) := high (mom m right31 1) - low (mom m (shape31 0) 1)
def q2 (m : List4 K31) := -low (mom m right31 1)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

structure Coefs (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] (G : Frame)
    (m : List4 ℝ) (a b c : K31) : Prop where
  p : Falls A (G.q0 m) a
  q : Falls A (G.q1 m) b
  r : Falls A (G.q2 m) c

lemma Near.coefs (h : Near A G) {m : List4 ℝ} {u : List4 K31} (p : At4 A m u) :
    Coefs A G m (q0 u) (q1 u) (q2 u) := by
  have e:=h.measure p (shape_at LineSite.Falls.zero) 1
  have f:=h.measure p right_at 1
  exact ⟨h.atHigh e,(h.atHigh f).sub (h.atLow e),(h.atLow f).neg⟩

lemma Coefs.eq {m : List4 ℝ} {a b c d e f : K31} (p : Coefs A G m a b c)
    (l : a=d) (s : b=e) (r : c=f) : Coefs A G m d e f :=
  ⟨p.p.val l,p.q.val s,p.r.val r⟩

set_option maxHeartbeats 1200000

lemma Near.first (h : Near A G) : Coefs A G G.B 30 4 8 :=
  (h.coefs h.atB).eq (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma Near.second (h : Near A G) : Coefs A G G.C 27 18 15 :=
  (h.coefs h.atC).eq (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma Coefs.test {m : List4 ℝ} {a b c s : K31} {t : ℝ} (p : Coefs A G m a b c)
    (k : Falls A t s) : Falls A (G.firstTest m t) (a+s*b+s^2*c) := by
  rw [G.first_form]
  exact (p.p.add (k.mul p.q)).add ((k.pow 2).mul p.r)

end

end LineEven
