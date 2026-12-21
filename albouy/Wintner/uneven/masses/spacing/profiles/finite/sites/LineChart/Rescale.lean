module

public import LineChart.Orders

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! A signed clock change is allowed in the coefficient equations.
It makes no assertion about continuation to an earlier physical time. -/

local notation "ps" => PowerSeries ℝ

lemma absorb {μ : List4 ℝ} {u v l a β δ t p w : ℝ}
    {J : Label→Label→ps} {P L Z : Label→ps} (r : Ledger μ u v l a β δ t p w J P L Z) :
    Ledger (a • μ) u v (a*l) 1 β δ t p w J P L Z where
  first := by simpa only [Pi.smul_apply,smul_eq_mul,one_mul] using r.first
  second := by simpa only [Pi.smul_apply,smul_eq_mul,one_mul] using r.second
  third := by simpa only [Pi.smul_apply,smul_eq_mul,one_mul] using r.third
  start := r.start
  law := r.law
  flat := r.flat

namespace Frame

variable {F : Frame} {s m k t β δ : ℝ}

lemma out_multiple (F : Frame) (s k : ℝ) :
    F.out s (Strait.moment (k • F.N s) F.X (Y s) 2)=k*F.edgeOut s 2 0 := by
  rw [edgeOut,F.raw_zero]
  have a : k • F.N s = fun j=> k*F.N s j+0*F.N s j := by ext i;simp
  rw [a,Strait.moment,mean_linear F.X (F.N s) (F.N s) k 0]
  rw [F.out_linear,zero_mul,add_zero]
  rfl

lemma amplitude (F : Frame) (s k : ℝ) (h : F.D s ≠ 0)
    (z : LineBasis.angle (k • F.N s) F.u F.v s≠0) : F.c s≠0 := by
  have x:=F.second_eq (k • F.N s) s
  rw [out_multiple] at x
  have w : F.edgeOut s 2 0≠0 := by
    intro e
    rw [e,mul_zero] at x
    exact div_ne_zero z (show (2:ℝ)≠0 by norm_num) x.symm
  exact neg_ne_zero.mpr (div_ne_zero w h)

lemma Good.vector (q : F.Good (t/δ) m) (e : 4*β^2=1) (d : δ≠0) :
    let r := F.c (t/δ)/(β*δ)
    q.axes.T=β • EqualStep.shape (r*δ) (r*t) := by
  intro r
  have b:=left_ne_zero_of_mul (LineBasis.normalize e d)
  funext i
  rw [q.first_column]
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [Y,EqualStep.shape,Pi.smul_apply,smul_eq_mul,Matrix.cons_val,r] <;>
    field_simp <;> ring

lemma Good.vanish {a p g : ℝ}
    (f : Family (k • F.N (t/δ)) F.u F.v (k*F.L (t/δ)) a β δ t p g)
    (e : 4*β^2=1) (d : δ≠0)
    (q : F.Good (t/δ) ((F.c (t/δ)/(β*δ)*a)*k)) (n : ℕ) :
    test q.axes n = 0 := by
  let r:=F.c (t/δ)/(β*δ)
  have z : r≠0:=div_ne_zero q.amplitude (LineBasis.normalize e d)
  obtain ⟨J,P,L,Z,o⟩:=f.data r z
  have ledger : Ledger q.axes.mass q.axes.u q.axes.v q.axes.rate 1 β (r*δ) (r*t)
      (r*p) ((r*g)^2) J P L Z := by
    have j:=absorb o
    rw [smul_smul,←mul_assoc] at j
    exact j
  exact pass q.fit (Axes.from_ledger ledger e (q.vector e d)).law n

end Frame

end

end LineChart
