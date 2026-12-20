module

public import Moor.Delay

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
lemma row₃ (a:All f) (b:All g):
    row (fun s=>f s*g s) 3=row f 0*row g 3+row f 1*row g 2+row f 2*row g 1+row f 3*row g 0:=by
  rw [row_mul a b,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>row f i*row g j)]
  simp [Finset.sum_range_succ]

structure Cubic (f:ℝ→ℝ) (A B C₀ E:ps) : Prop extends Triple f A B C₀ where
  third : row f 3=E

lemma Triple.plus_one (a:Triple f A B C₀) : Cubic f A B C₀ (row f 3):=⟨a,rfl⟩
namespace Cubic
lemma base (a:Cubic f A B C₀ E): row f 0=A:=row_base a.start
lemma const (a:ℝ) : Cubic (fun _=>a) (pc a) 0 0 0:=
  ⟨Triple.const a,constant a (by decide)⟩

lemma same (a:Cubic f A B C₀ E) (e:f=ᶠ[atTop] g):Cubic g A B C₀ E:=
  ⟨a.toTriple.congr e,(row_congr a.all e 3).symm.trans a.third⟩

lemma plus (a:Cubic f A B C₀ E) (b:Cubic g F P T H):
    Cubic (fun s=>f s+g s) (A+F) (B+P) (C₀+T) (E+H):=
  ⟨a.toTriple.add b.toTriple,by rw [row_add a.all b.all,a.third,b.third]⟩

lemma minus (a:Cubic f A B C₀ E) (b:Cubic g F P T H):
    Cubic (fun s=>f s-g s) (A-F) (B-P) (C₀-T) (E-H):=
  ⟨a.toTriple.sub b.toTriple,by rw [row_sub a.all b.all,a.third,b.third]⟩

lemma prod (a:Cubic f A B C₀ E) (b:Cubic g F P T H):
    Cubic (fun s=>f s*g s) (A*F) (A*P+B*F) (A*T+B*P+C₀*F)
       (A*H+B*T+C₀*P+E*F):=by
  refine ⟨a.toTriple.mul b.toTriple,?_⟩
  rw [row₃ a.all b.all,a.base,b.base,a.next,b.next,a.last,b.last,a.third,b.third]

lemma scalar (a:Cubic f A B C₀ E) (x:ℝ):
    Cubic (fun s=>x*f s) (pc x*A) (pc x*B) (pc x*C₀) (pc x*E):=by
  simpa only [zero_mul,add_zero] using (const x).prod a
lemma down (a:Triple f A B C₀):
    Cubic (fun s=>f s/s) 0 A B C₀:=
  ⟨a.slide,(bump a.all 2).trans a.last⟩
lemma agree (a:Cubic f A B C₀ E) (b:Cubic g F P T H) (e:f=ᶠ[atTop] g):
    A=F ∧ B=P ∧ C₀=T ∧ E=H:=by
  have q:=a.same e
  exact ⟨q.start.unique b.start,q.next.symm.trans b.next,
    q.last.symm.trans b.last,q.third.symm.trans b.third⟩
end Cubic

end Moor
