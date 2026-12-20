module

public import EqualStep.LevelTable
public import EqualStep.Leading
public import EqualStep.Homogeneous

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Level

def dummy (s : Site) (x : Wire) : Data :=
  ⟨constant s 0,constant s 0,constant s 0,constant s 1,x,constant s 0,constant s 0⟩
def mulP (s : Site) (x y : Wire) := testP s (dummy s x) y

def body (s : Site) (a w x y : Wire) : Data :=
  let k:=scale s 84 (mulP s x y)
  ⟨times s a y,a,constant s 0,k,times s k x,neg (testJ s (dummy s x) y),w⟩

variable {x y u z : Wire}

lemma ok (i : Sound s X x t) (j : Sound s X y r) :
    Sound s X (mulP s x y) (cutP t r) ∧ Sound s X (testJ s (dummy s x) y) (cutJ t r) := by
  have g : Given s X (dummy s x) r 0 0 1 t 0 0 := by
    refine ⟨?_,Sound.zero _ _,Sound.zero _ _,Sound.unit _ _,i,Sound.zero _ _,Sound.zero _ _⟩
    simpa [dummy] using Sound.zero s X
  exact ⟨g.testP j,g.testJ j⟩

lemma body_ok (i : Sound s X x t) (j : Sound s X y r) (h : Sound s X u a) (l : Sound s X z w) :
    Given s X (body s u z x y) r a 0 (84*cutP t r) (84*cutP t r*t) (-cutJ t r) w := by
  obtain ⟨v,k⟩:=ok i j
  have d: Sound s X (scale s 84 (mulP s x y)) (84*cutP t r) := by
    simpa only [Int.cast_ofNat] using v.scaleBy 84
  exact ⟨h.multiply j,h,Sound.zero _ _,d,d.multiply i,k.minus,l⟩

def Trial (a w t r : ℝ) :=
  ∃ J P L N, Script r a 0 (84*cutP t r) (84*cutP t r*t) (-cutJ t r) w J P L N

lemma change (e : a≠0) (h : cutP t r≠0)
    (f : 84*p*cutP t r= -cutJ t r) (d : Script r a 0 1 t p w J P L N) :
    ∃ b v, b≠0 ∧ Trial b v t r := by
  have q : 84*cutP t r≠0 := mul_ne_zero (by norm_num) h
  have u:=d.change (ε:=1) (by norm_num) q
  have l : 84*cutP t r*p= -cutJ t r := by rw [mul_right_comm,f]
  exact ⟨_,_,mul_ne_zero q e,_,_,_,_,by simpa only [one_mul,mul_one,l] using u⟩

def probe (s : Site) (a x y : Wire) (h : ℕ) (v : Wire) :=
  times s (times s (power s a h) (power s (mulP s x y) 3)) v

lemma Trial.read (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0)
    {v : Wire} {b : ℝ} {l : ℤ} {m n h : ℕ}
    (i : Sound s X x t) (j : Sound s X y r) (c : Sound s X u a) (p : Sound s X z w)
    (g : Sound s X v b) (l₀ : l≠0) (m₀ : m≠0)
    (r₀ : expected s (body s u z x y) n (mulQ s l m (probe s u x y h v))=true) :
    b=0 := by
  obtain ⟨J,P,L,N,a₀⟩:=k
  have d:=(c.power h).multiply ((ok i j).1.power 3)
  have eq:=(body_ok i j c p).force_zero a₀ ((d.multiply g).fraction l m) r₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (div_ne_zero (by exact_mod_cast l₀) (by exact_mod_cast m₀)))).resolve_left
    (mul_ne_zero (pow_ne_zero h e) (pow_ne_zero 3 q))

end Level

end EqualStep.Pack
