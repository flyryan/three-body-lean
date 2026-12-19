module

public import Lath.Normal

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

lemma cancel {T A : Block} {a b c d e f : ps}
    (u : Head T.x a) (v : Head T.y b) (w : Head T.z c)
    (D : Head (fun t=>A.x t / t) d)
    (E : Head (fun t=>A.y t / t) e)
    (F : Head (fun t=>A.z t / t) f)
    (r : a*d+b*e+c*f=0) : Full (T.act A) := by
  have h := ((u.mul D).add (v.mul E)).add (w.mul F)
  rw [r] at h
  intro n
  refine (h.unshift n).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
  dsimp only [Block.act]
  field_simp

lemma next {T A : Block} {a b c d e f : ps} {u v : ℝ→ℝ}
    (l : Normal u v (T.act A) 0)
    (x : Head T.x a) (y : Head T.y b) (z : Head T.z c)
    (D : Head A.x d) (E : Head A.y e) (F : Head A.z f)
    (r : a*d+b*e+c*f=0) : Head (fun t => t*u t) 0 := by
  have h := ((x.mul D).add (y.mul E)).add (z.mul F)
  rw [r] at h
  have p := Pier.Run.zero (f:=u) (R:=T) (B:=A) (n:=1) ⟨v,l⟩ (by decide) (by
    simpa only [Nat.sub_self,pow_zero,one_mul,Block.act] using h)
  simpa only [pow_one] using p

lemma simple {T : Label→ℝ} (s : Separate m I q v u) (i : proj m T x u = 0)
    (j : proj m T x (force m u)=0) :
    Head (fun t=>proj m T x (q t) /t) 0 := by
  simpa only [i,j,map_zero,mul_zero,sub_zero] using scaled s T x

end Lath
