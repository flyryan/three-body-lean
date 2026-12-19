module

public import Pier.Table

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β 0) (e : Drift B N R S 0)
include d e

lemma xrow (p : Head (fun t=>t*R.y t) G) :
    (∃ A, Head (fun t=>t*B.x t) A ∧ D 1 (D 2 A)=ray k * G) ∧
    ∃ A, Head (fun t=>t^2*N.x t) A ∧ D 2 (D 3 A)=G := by
  obtain ⟨F,i⟩ := e.xx
  obtain ⟨V,j⟩ := e.xz
  constructor
  · have w := ((i.mul d.bxs).add (p.mul d.bys)).add (j.mul d.bzs)
    simp only [map_zero,mul_zero,zero_add,add_zero,mul_comm G] at w
    have h := Run.up (show Run B.x R B from e.bx) (n:=1) (by decide) (w.congr (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t r
      dsimp only [Block.act]
      norm_num
      field_simp))
    simpa only [pow_one] using h
  have w := ((i.mul d.nxs).add (p.mul d.nys)).add (j.mul d.nzs)
  simp only [mul_zero,zero_add,add_zero,mul_one] at w
  exact e.nx.up (n:=2) (by decide) (w.congr (Eventually.of_forall fun t=>by
    dsimp only [Block.act]
    norm_num
    ring))

lemma zrow (p : Head (fun t=>t*R.y t) G)
    (q : Head (fun t=>t^2*S.y t) H) :
    (∃ A, Head (fun t=>t^2*B.z t) A ∧ D 2 (D 3 A)=ray k * H) ∧
    ∃ A, Head (fun t=>t^3*N.z t) A ∧ D 3 (D 4 A)=H := by
  have g : Head (fun t=>t*S.y t) 0 := by
    apply drop (F:=H)
    simpa only [pow_two,mul_assoc] using q
  obtain ⟨t,s⟩ := lower d e g
  obtain ⟨⟨_,r,_⟩,⟨_,h,_⟩⟩ := xrow d e p
  obtain ⟨_,j⟩ := e.zz
  constructor
  · have w := ((e.zx.mul r).add (q.mul d.bys)).add (j.mul t)
    simp only [zero_mul,mul_zero,zero_add,add_zero,mul_comm H] at w
    exact e.bz.up (n:=2) (by decide) (w.congr (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t k
      dsimp only [Block.act]
      norm_num
      field_simp))
  have w := ((e.zx.mul h).add (q.mul d.nys)).add (j.mul s)
  simp only [zero_mul,zero_add,mul_zero,add_zero,mul_one] at w
  exact e.nz.up (n:=3) (by decide) (w.congr (Eventually.of_forall fun t=>by
    dsimp only [Block.act]
    norm_num
    ring))

lemma equalize (p : Head (fun t=>t*R.y t) G)
    (q : Head (fun t=>t^2*S.y t) H) : D 4 G = D 1 H - px*pc a*D 5 H := by
  obtain ⟨⟨_,r,i⟩,⟨_,h,j⟩⟩ := xrow d e p
  obtain ⟨⟨_,t,l⟩,⟨_,s,v⟩⟩ := zrow d e p q
  exact identity i j l v (table d (r:=id) r
    (by simpa only [pow_two,id_eq,mul_assoc] using h)
    (by simpa only [pow_two,id_eq,mul_assoc] using t)
    (by simpa only [show (3:ℕ)=2+1 from rfl,pow_succ,id_eq,mul_assoc,pow_zero,one_mul] using s))

end Pier
