module

public import EqualStep.Horner

@[expose] public section
namespace EqualStep.Pack
open Finset

def syzygy (s : Site) (x y : Wire) (a b u v : Grid) (c : ℤ) (f : Wire) (l : Seq) : Bool :=
  let h:= fun g => mat s x y g
  vanishes s (sub (total (times s (h a) (h u)) (times s (h b) (h v)))
    (scale s c (times s f (lin s y l))))

lemma eliminate {s : Site} {X : List ℝ} {x y f : Wire} {m t r : ℝ}
    {a b u v : Grid} {c : ℤ} {l : Seq}
    (i : Sound s X x m) (j : Sound s X y t) (h : Sound s X f r)
    (k : syzygy s x y a b u v c f l=true)
    (g : eval m t a=0) (g' : eval m t b=0)
    (e : c≠0) (z : r≠0) : monoEval t l=0 := by
  have w:=(((i.mat j a).multiply (i.mat j u)).add
    ((i.mat j b).multiply (i.mat j v))).eq ((h.multiply (j.lin l)).scaleBy c) k
  rw [g,g',zero_mul,zero_mul,zero_add] at w
  exact (mul_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_left
    (by exact_mod_cast e))).resolve_left z

end EqualStep.Pack
