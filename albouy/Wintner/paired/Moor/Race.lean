module

public import Moor.Erase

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
lemma positive (e:δ A = B*A) (p:0<cc B): A=0:=
  eig e (fun n=>ne_of_gt (by positivity))

lemma forced (h:Read g B) (a:All f) (t:All l)
    (d:Jetty.Flow f (fun s=>g s*f s+l s)) (p:Erased f n) :
    δ (row f n)=(pc (n/3:ℝ)+B)*row f n+row l n:=by
  have q:=(h.mul (head a))
  have b:=p.drive a (q.add (head t)).all d
  rw [row_add q.all t,p.lower a h.all,row_base h] at b
  linear_combination -b

lemma delay (h:Read g B) (a:All f) (t:All l)
    (d:Jetty.Flow f (fun s=>g s*f s+l s)) (b:0<cc B) (p:Erased l n) : Erased f n:=by
  induction n with
  | zero=>exact Erased.any _
  | succ n ih=>
    have v:=ih (p.reduce n.le_succ)
    apply v.add
    apply positive (B:=pc (n/3:ℝ)+B)
    · have e:=forced h a t d v
      rw [p n n.lt_succ_self,add_zero] at e
      exact e
    rw [map_add,PowerSeries.constantCoeff_C];positivity

lemma row_left (p:Erased f n) (a:All f) (b:Read g B)
    (e:(fun s=>g s*f s) =ᶠ[atTop] l) :
    B*row f n=row l n:=by
  have q:=row_congr (b.mul (head a)).all e n
  rwa [p.lower a b.all,row_base b] at q

end Moor
