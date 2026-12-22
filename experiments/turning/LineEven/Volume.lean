module

public import LineEven.Seed

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 output_real)

open LineArea LineBasis LineSeries Finset
open LineJet (lin Slot volume normTerm normSq factorAt loadTerm)

def multiplier (s a : K31) := 4*(a*c31 s*d31 s)
def observation (s a : K31) (n : ℕ) := output (seed s a) n / multiplier s a

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

lemma Node.volume (h : Node A G t m s a) (y : G.Good t m) {n : ℕ} (e : n≤10) :
    Falls A (test y.pivot n) (observation s a n) := by
  have p:=h.reads e
  rw [output_real] at p
  have k : Falls A (4*y.pivot.det) (multiplier s a) := by
    rw [Axes.det,show y.pivot.d=0 from rfl,mul_zero,sub_zero,show y.pivot.δ=1 from rfl,one_mul]
    exact (LineSite.Falls.nat 4).mul ((h.size.mul h.scale).mul (h.near.determinant h.dir))
  have d : multiplier s a≠0 :=
    mul_ne_zero (by decide) (mul_ne_zero (mul_ne_zero h.nz h.amp) h.gap)
  have r:=p.div k d
  change Falls A (4*y.pivot.det * test y.pivot n / (4*y.pivot.det)) _ at r
  rwa [mul_div_cancel_left₀ _ (k.nonzero d)] at r

end

end LineEven
