module

public import Quay.Speed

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
namespace Frame
variable (d:Frame X Y)
include d

lemma apply (f g : fn) : Apply X Y (left X Y f g) (right X Y f g) f g := by
  constructor <;> filter_upwards [d.valid] with s h <;>
    unfold left right <;> field_simp <;> unfold det <;> ring

lemma left_smooth (a:Smooth f) (b:Smooth g) : Smooth (left X Y f g) := by
  have u:=smooth d.first.x
  have v:=smooth d.first.y
  have w:=smooth d.second.x
  have z:=smooth d.second.y
  exact ((a.mul z).sub (v.mul b)).div ((u.mul z).sub (v.mul w)) d.valid

lemma right_smooth (a:Smooth f) (b:Smooth g) : Smooth (right X Y f g) := by
  have u:=smooth d.first.x
  have v:=smooth d.first.y
  have w:=smooth d.second.x
  have z:=smooth d.second.y
  exact ((u.mul b).sub (a.mul w)).div ((u.mul z).sub (v.mul w)) d.valid

lemma unique (a:Apply X Y f g i j) (b:Apply X Y h k i j) :
    (f=ᶠ[atTop] h) ∧ (g=ᶠ[atTop] k) := by
  constructor <;>
    filter_upwards [d.valid,a.1,a.2,b.1,b.2] with s v u₁ u₂ w₁ w₂ <;>
    apply (mul_right_cancel₀ v) <;> unfold det
  · linear_combination Y.y s*(u₁-w₁) - X.y s*(u₂-w₂)
  · linear_combination -Y.x s*(u₁-w₁) + X.x s*(u₂-w₂)

lemma rule (a:Smooth f) (b:Smooth g) (c:Apply X Y f g i j) (p:Flow i i') (q:Flow j j')
    (d₁:∀ᶠ s in atTop,f' s*X.x s+g' s*X.y s=i' s-f s*(X.u s-X.x s)-g s*(X.v s-X.y s))
    (d₂:∀ᶠ s in atTop,f' s*Y.x s+g' s*Y.y s=j' s-f s*(Y.u s-Y.x s)-g s*(Y.v s-Y.y s)) :
    Flow f f' ∧ Flow g g' := by
  obtain ⟨u,a⟩:=a
  obtain ⟨v,b⟩:=b
  have h:=((a.mul d.first.x).add (b.mul d.first.y)).unique p c.1
  have k:=((a.mul d.second.x).add (b.mul d.second.y)).unique q c.2
  have hh : Apply X Y u v (fun s=>f' s*X.x s+g' s*X.y s) (fun s=>f' s*Y.x s+g' s*Y.y s) := by
    constructor
    · filter_upwards [h,d₁] with s r y
      change u s*X.x s+f s*(X.u s-X.x s)+(v s*X.y s+g s*(X.v s-X.y s))=i' s at r
      linarith only [r,y]
    · filter_upwards [k,d₂] with s r y
      change u s*Y.x s+f s*(Y.u s-Y.x s)+(v s*Y.y s+g s*(Y.v s-Y.y s))=j' s at r
      linarith only [r,y]
  obtain ⟨r,t⟩:=d.unique hh (f:=u) (g:=v) (h:=f') (k:=g') ⟨Eventually.of_forall fun _=>rfl,Eventually.of_forall fun _=>rfl⟩
  exact ⟨a.congr r,b.congr t⟩

end Frame

end Quay
