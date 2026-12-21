module

public import LineSite.Impulse

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineArea LineBasis LineSeries Finset
open LineJet (lin Slot volume normTerm normSq factorAt loadTerm)

variable {D : Axes} {x : LineJet.Positions} {q : Tape ℝ} {n r : ℕ}
  {c : Col} {i j : Label}

lemma doubled (u v w : Vec ℝ) :
    LineSeries.triple u (fun i=>2*v i) w=2*bracket u v w := by
  simp only [LineSeries.triple,bracket_eq,diff]
  ring

lemma actual (D : Axes) (x : LineJet.Positions) (i j k : ℕ) :
    LineSeries.triple (body D x .long i) (body D x .side j) (body D x .top k)=
      4*D.det*volume (x .first i) (x .second j) (x .third k) := by
  have e:=D.volume_map (point D (x .first i)) (point D (x .second j)) (point D (x .third k))
  rw [column_point,column_point,column_point] at e
  have u : D.det≠0:=D.free
  have z : LineSeries.triple (point D (x .first i))
      (fun j'=>2*point D (x .second j) j') (point D (x .third k))=
      4*D.det*volume (x .first i) (x .second j) (x .third k) := by
    rw [doubled,e]
    field_simp
    ring
  have eq (p : ℕ) (c : Col) : body D x c p=fun r=>scale c*point D (x (slot c) p) r:=rfl
  simp only [eq,scale,slot,one_mul]
  exact z

theorem output_real (D : Axes) (n : ℕ) :
    output (system D) n = 4*D.det*test D n := by
  have h:=run_match (steps (table D)) (n-1)
  rw [output,LineSeries.measure,LineSeries.sum_range,test,LineJet.count,Finset.mul_sum]
  apply sum_congr rfl
  intro i y
  have t:=mem_range.mp y
  rw [LineSeries.sum_range,Finset.mul_sum]
  apply sum_congr rfl
  intro j z
  have l:=mem_range.mp z
  rw [h.atBody _ i (by omega),h.atBody _ j (by omega),h.atBody _ (n-i-j) (by omega),
    actual]

def multiplier (s a : K31) := 4*(c31 s*(a*c31 s^3*d31 s))
def observation (s a : K31) (n : ℕ) := output (seed s a) n / multiplier s a

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

lemma Node.volume (h : Node A G t m s a) (y : G.Good t m) {n : ℕ} (e : n≤10) :
    Falls A (test y.axes n) (observation s a n) := by
  have p:=h.reads e
  rw [output_real] at p
  have k : Falls A (4*y.axes.det) (multiplier s a) := by
    rw [Axes.det,show y.axes.d=0 from rfl,mul_zero,sub_zero]
    exact (Falls.nat 4).mul (h.scale.mul ((h.size.mul (h.scale.pow 3)).mul (h.near.determinant h.dir)))
  have d : multiplier s a≠0 :=
    mul_ne_zero (by decide) (mul_ne_zero h.amp
      (mul_ne_zero (mul_ne_zero h.nz (pow_ne_zero _ h.amp)) h.gap))
  have r:=p.div k d
  change Falls A (4*y.axes.det * test y.axes n / (4*y.axes.det)) _ at r
  rwa [mul_div_cancel_left₀ _ (k.nonzero d)] at r

end

end LineSite
