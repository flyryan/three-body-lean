module

public import Moor.Triple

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
namespace Bare
lemma plus (a:Bare f A) (b:Bare g B) : Bare (fun s=>f s+g s) (A+B) :=by
  simpa only [add_zero] using a.add b
lemma minus (a:Bare f A) (b:Bare g B) : Bare (fun s=>f s-g s) (A-B) :=by
  simpa only [sub_zero] using a.sub b
lemma prod (a:Bare f A) (b:Bare g B) : Bare (fun s=>f s*g s) (A*B) :=by
  simpa only [mul_zero,zero_mul,add_zero] using a.mul b
lemma pow (a:Bare f A) (n:ℕ) : Bare (fun s=>f s^n) (A^n) :=by
  induction n with
  | zero => simpa using Triple.const 1
  | succ n ih => simpa only [pow_succ] using ih.prod a
lemma scale (a:Bare f A) (t:ℝ) : Bare (fun s=>t*f s) (pc t*A):=
  (Triple.const t).prod a
lemma small (a:Bare f A) (hn:0<n) (h:n<3) : row f n=0:=by
  rcases show n=1 ∨ n=2 by omega with r|r
  · rw [r,a.next]
  rw [r,a.last]
lemma far (a:All f):Bare (fun s=>f s/s^3) 0:=by
  have r:=((Triple.mk (head a) (rfl:row f 1=row f 1) (rfl:row f 2=row f 2)).slide.slide.slide)
  exact r.congr (Eventually.of_forall fun s=>by dsimp;ring)
lemma of_rows (a:Read f A) (e:∀n,0<n→n<3→ row f n=0) : Bare f A:=
  ⟨a,e 1 (by decide) (by decide),e 2 (by decide) (by decide)⟩
lemma driven (a:Read f A) (b:Bare g B) (d:Jetty.Flow f g):Bare f A:=by
  apply of_rows a
  intro n hn hn'
  apply eig (B:=pc (n/3:ℝ))
  · exact sub_eq_zero.mp ((low a.all b.all d hn').symm.trans (b.small hn hn'))
  intro k
  rw [PowerSeries.constantCoeff_C]
  positivity
lemma home (a:Read f A) (b:Bare g B)
    (d:Jetty.Flow f (fun s=>g s-f s)):Bare f A:=by
  apply of_rows a
  intro n hn hn'
  have l:=low a.all (b.start.sub a).all d hn'
  rw [row_sub b.all a.all,b.small hn hn',zero_sub] at l
  apply eig (B:=pc (n/3:ℝ)-1)
  · rw [sub_mul,one_mul]
    linear_combination -l
  intro k
  rw [map_sub,PowerSeries.constantCoeff_C,map_one]
  have l₁:(0:ℝ)<n:=by exact_mod_cast hn
  have l₂:(n:ℝ)<3:=by exact_mod_cast hn'
  by_cases e:k=0
  · rw [e,Nat.cast_zero]
    linarith
  have l₃: (1:ℝ)≤k:=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr e)
  linarith
end Bare

end Moor
