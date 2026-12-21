module

public import LinePath.Travel

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical

lemma triple_scale (a b c : ℝ) (X Y Z : Vec ℝ) :
    triple (a • X) (b • Y) (c • Z)=(a*b*c)*triple X Y Z := by
  have sc (c : ℝ) (X : Vec ℝ) (i j : Label) : LineSeries.diff (c • X) i j=c*LineSeries.diff X i j := by
    simp only [LineSeries.diff,Pi.smul_apply,smul_eq_mul,mul_sub]
  simp only [triple,sc]
  ring

lemma homogeneous {t : ℝ} (h : t≠0) (d : Seed ℝ) (n : ℕ) :
    t*output (dilate d t) n=t^n*output d n := by
  let r:=run (dilate d t) (n-1)
  let q:=run d (n-1)
  have f (c : Col) (k : ℕ) (hk : k≤n) : r.body c k=(t^k*weight t c) • q.body c k :=
    funext fun i=>(stages h (n-1) d).col _ _ (by omega) i
  change t*measure r n=_*measure q n
  rw [LineSeries.measure,LineSeries.measure,sum_range,sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have z:=Finset.mem_range.mp ha
  rw [sum_range,sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have y:=Finset.mem_range.mp hb
  rw [f .long a (by omega),f .side b (by omega),f .top (n-a-b) (by omega),triple_scale]
  simp only [weight,mul_one]
  have x : t^n=t^a*t^b*t^(n-a-b) := by
    rw [←pow_add,←pow_add];congr 1;omega
  rw [x]
  field_simp

lemma change_scale (d : Seed ℝ) (t a e u z : ℝ) :
    dilate (d.change a e u z) t=d.change (t*a) (t*e) (t*u) (t^2*z) := by
  simp only [dilate,Seed.change,smul_add,smul_smul]

end LinePath
