module

public import EqualStep.Level

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Level

def quad (s : Site) (x y m u : Wire) (aa ab ac ad ae af : Grid) :=
  let f:=mat s x y
  total (f aa)
    (total (times s m (total (f ab) (times s m (f ad))))
      (times s u (total (total (f ac) (times s m (f ae))) (times s u (f af)))))

noncomputable def form (t r M U : ℝ) (aa ab ac ad ae af : Grid) :=
  let f:=eval t r
  f aa+(M*(f ab+M*f ad)+U*((f ac+M*f ae)+U*f af))

lemma quad_ok {x y m u : Wire}
    (i : Sound s X x t) (j : Sound s X y r) (c : Sound s X m a) (p : Sound s X u w)
    (aa ab ac ad ae af : Grid) :
    Sound s X (quad s x y m u aa ab ac ad ae af) (form t r a w aa ab ac ad ae af) :=
  (i.mat j aa).add ((c.multiply ((i.mat j ab).add (c.multiply (i.mat j ad)))).add
    (p.multiply (((i.mat j ac).add (c.multiply (i.mat j ae))).add (p.multiply (i.mat j af)))))

end Level

end EqualStep.Pack
