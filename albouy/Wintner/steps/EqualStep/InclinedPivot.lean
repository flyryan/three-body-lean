module

public import EqualStep.Inclined6
public import EqualStep.Inclined7

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Inclined
set_option exponentiation.threshold 2048

/-- After rescaling by the nonzero denominator of the mass ratio. -/
def Trial (r a t p w : ℝ) :=
  ∃ J P L N, Script r (bottom t*a) (1/2) (bottom t) (bottom t*t) p w J P L N

lemma reduce (e : a≠0) (h : 0<r) (b : ¬(r=1 ∧ t=1)) (q : cutP t r=0)
    (d : Script r a β 1 t p w J P L N) (x : β=1/2 ∨ β= -1/2) :
    ∃ A v w, A≠0 ∧ Trial r A t v w := by
  have nz := (excluded h b q).2.2.2
  rcases x with g|g
  · have y:=d.change (ε:=1) (by norm_num) nz
    exact ⟨a,bottom t*p,bottom t^2*w,e,_,_,_,_,by simpa only [one_mul,mul_one,g] using y⟩
  · have y:=d.change (ε:=-1) (by norm_num) (neg_ne_zero.mpr nz)
    exact ⟨-a,bottom t*p,bottom t^2*w,neg_ne_zero.mpr e,_,_,_,_,by
      rw [show -1*β=1/2 by rw [g];ring, neg_mul_neg,one_mul,mul_one,neg_sq,
        neg_mul,←mul_neg] at y
      exact y⟩

lemma Trial.read (k : Trial r a t p w) (q : cutP t r=0)
    (f : factor a t≠0) {x y u v z : Wire} {b : ℝ} {l : ℤ} {m n : ℕ}
    (i : Sound s X x a) (j : Sound s X y t) (c : Sound s X u p) (h : Sound s X v w)
    (e : Sound s X z b) (l₀ : l≠0) (m₀ : m≠0)
    (r₀ : expected s (body s x y u v) n
      (mulQ s l m (times s (base s x y) z))=true) :
    b=0 := by
  obtain ⟨J,P,L,N,a₀⟩:=k
  have eq:=(body_ok i j q c h).force_zero a₀ (((base_ok i j).multiply e).fraction l m) r₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (div_ne_zero (by exact_mod_cast l₀) (by exact_mod_cast m₀)))).resolve_left f

open Check6 in
lemma pitch_eq (k : Trial r a t p w) (q : cutP t r=0) (f : factor a t≠0) :
    p=val pitchLaw a t := by
  let V:=[a,p,w,t]
  have i : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u : Sound panel V pitch p := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have v : Sound panel V norm w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  exact sub_eq_zero.mp (k.read q f i j u v (u.diff (i.mapQ j pitchLaw))
    (l:=19795) (m:=12) (n:=4) (by decide) (by decide) ok)

open Check7 in
lemma norm_eq (k : Trial r a t (val pitchLaw a t) w) (q : cutP t r=0) (f : factor a t≠0) :
    w=val normLaw a t := by
  let V:=[a,w,t]
  have i : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have v : Sound panel V norm w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  exact sub_eq_zero.mp (k.read q f i j (i.mapQ j pitchLaw) v (v.diff (i.mapQ j normLaw))
    (l:=-19795) (m:=96) (n:=5) (by decide) (by decide) ok)

end Inclined

end EqualStep.Pack
