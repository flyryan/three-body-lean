module

public import Jetty.Mild

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
structure Signal (w v:Profile) (c₁ a₁ b₁ c₂ a₂ b₂ L :ℝ) : Prop where
  left : Branch w (denom w) (invr w)
  right : Branch v (denom v) (invr v)
  system : ∃ a k l p h H : ps,∃ x y z:ℝ, Ray a (2/3) x ∧ Ray k 1 y ∧ Ray l 1 z ∧ Mild H ∧
    Coasting a k l p h (line 1 L*(load w c₁ a₁ b₁ +load v c₂ a₂ b₂)) H

variable {a₁ a₂ b₁ b₂ c₁ c₂ L:ℝ}

lemma Signal.swap (h:Signal w v c₁ a₁ b₁ c₂ a₂ b₂ L) : Signal v w c₂ a₂ b₂ c₁ a₁ b₁ L :=
  ⟨h.right,h.left,by simpa only [add_comm (load v c₂ a₂ b₂)] using h.system⟩

theorem Signal.matching (h:Signal w v c₁ a₁ b₁ c₂ a₂ b₂ L)
    (m:mixed w) (k:c₁≠0) (e:¬(a₁=0 ∧ b₁=0)) :
    w=v ∧ c₁*a₁+c₂*a₂=0 ∧ c₁*b₁+c₂*b₂=0 := by
  obtain ⟨Ω,o,⟨P⟩⟩:=get_spot m h.left
  obtain ⟨a,k₀,l,p,h₀,H,x,y,z,f,g,r,b,c⟩:=h.system
  obtain ⟨_,j⟩:=b P
  have lne : P.lin 1 L≠0 := P.lin_ne (by simp)
  by_cases wt : w=v
  · subst v
    refine ⟨rfl,?_⟩
    by_contra n
    exact mul_ne_zero lne (P.lin_ne n) (c.obstruction f g r
      (P.shared_load.times (Clear.line P 1 L)) j)
  · have kc : P.ext c₁≠0:=(map_ne_zero_iff P.ext P.ext.injective).2 k
    exact False.elim (mul_ne_zero lne (mul_ne_zero kc (P.lin_ne e)) (c.obstruction f g r
      ((P.unique_load h.right wt).times (Clear.line P 1 L)) j))

end Jetty
