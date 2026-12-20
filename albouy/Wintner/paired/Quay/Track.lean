module

public import Quay.Constraint

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
variable {Z:Path}
lemma Bent.rate (b:Bent U Z f g) :
    Flow (bend Z f g) (fun s=> -ang Z s+
      2*(rear U Z s-radial Z s)*bend Z f g s+2*U.b s*(bend Z f g s)^2) := by
  refine ((b.left.div b.right b.live).add b.pair.tilt).congr ?_
  filter_upwards [b.live,b.agree] with s y a
  simp only [bend,twist,front,rear] at a ⊢
  field_simp at a ⊢
  linear_combination -2*g s*a

lemma Bent.first (b:Bent U Z f g) (m:Moves U V) :
    Flow (front U Z) (fun s=>front U Z s-(front U Z s)^2+front V Z s/s^3-
      U.b s*(radial Z s-front U Z s)*bend Z f g s) := by
  refine (m.front_rule b.pair).congr ?_
  filter_upwards [b.agree] with s a;rw [a];ring

def coeff (U V:Mat) (Z:Path) (h:fn) (s:ℝ) :=
  3*(radial Z s-front U Z s)*(rear U Z s-radial Z s+U.b s*h s)+
    ((Z.P s-front V Z s)/s^3-Z.R s)

lemma Bent.balance (b:Bent U Z f g) (m:Moves U V) :
    ∀ᶠ s in atTop,3*(radial Z s-front U Z s)*ang Z s=
      coeff U V Z (bend Z f g) s*bend Z f g s+(tide Z s-twist V Z s)/s^3 := by
  have r:=(m.twist_rule b.pair).unique
    (b.pair.ang.add ((b.pair.radial.sub (b.first m)).mul b.rate)) b.agree
  filter_upwards [b.agree,r] with s t u
  unfold coeff
  rw [t] at u
  linear_combination u

end Quay
