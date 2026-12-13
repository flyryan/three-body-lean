module

public import ThreeBody.GrowingExample

/-! # All three sides and the area can start increasing despite an imminent first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Axis
open Scalene (Plane)

theorem negative_rate [CompleteSpace E] (hq : triangle Q) (hn : NoSpin M Q V)
    (h : A M Q V < 0 ∨ C M Q V < 0) :
    HitsLine M (Q,V) ∧
      (A M Q V < 0 → untilLine M (Q,V) < -(A M Q V)⁻¹) ∧
      (C M Q V < 0 → untilLine M (Q,V) < -(C M Q V)⁻¹) := by
  have H := alignment_if_nonpositive (Z := (Q,V)) hq hn (h.imp le_of_lt le_of_lt)
  obtain ⟨q,v,he,G⟩ := H.endpoints
  have ha : q 0 = Q := congrArg Prod.fst he
  have hb : v 0 = V := congrArg Prod.snd he
  obtain ⟨h₁,h₂⟩ := two_clocks (G.segment (by rwa [ha,hb]))
  refine ⟨H,fun h => ?_,fun h => ?_⟩
  · simpa only [ha,hb,zero_sub] using h₁.deadline G.start (by rwa [ha,hb])
  simpa only [ha,hb,zero_sub] using h₂.deadline G.start (by rwa [ha,hb])

namespace Growing

variable {g : ℝ} (hg : 0 < g)

theorem before_one : HitsLine (body g hg) (startQ,startV) ∧
    untilLine (body g hg) (startQ,startV) < 1 := by
  have h := (rates hg).2
  have he := h.trans_lt (by norm_num : (-1:ℝ) < 0)
  obtain ⟨H,_,ht⟩ := negative_rate geometry.1 (still hg) (Or.inr he)
  exact ⟨H,by simpa [h] using ht he⟩

theorem sides {p : ℝ → Bodies Plane} (hp : p 0 = startQ) (hd : HasDerivAt p startV 0) :
    HasDerivAt (fun s => d12 (p s)) 832 0 ∧
    HasDerivAt (fun s => d23 (p s)) 10404 0 ∧
    HasDerivAt (fun s => d13 (p s)) 4402 0 := by
  have h₁ : HasDerivAt (fun s => (p s).1) startV.1 0 := hd.fst
  have h₂ : HasDerivAt (fun s => (p s).2.1) startV.2.1 0 := hd.snd.fst
  have h₃ : HasDerivAt (fun s => (p s).2.2) startV.2.2 0 := hd.snd.snd
  refine ⟨?_,?_,?_⟩
  · convert! (h₂.sub h₁).norm_sq using 1
    norm_num [hp,startV,startQ,Scalene.xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  · convert! (h₃.sub h₂).norm_sq using 1
    norm_num [hp,startV,startQ,Scalene.xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  convert! (h₃.sub h₁).norm_sq using 1
  norm_num [hp,startV,startQ,Scalene.xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]

theorem area {p : ℝ → Bodies Plane} (hp : p 0 = startQ) (hd : HasDerivAt p startV 0) :
    HasDerivAt (fun s => √(sheet (body g hg) (p s))) 1836 0 := by
  obtain ⟨dx,dy⟩ := axes_deriv (body g hg) hd
  have hr : triangle (p 0) := hp.symm ▸ geometry.1
  obtain ⟨hu,hw⟩ := components_eq (V := startV) hr (by rw [hp];exact still hg)
  convert! root_deriv (v := fun _ => x startV) dx dy hu hw (positive (body g hg) hr) using 1
  rw [hp,(rates hg).1,(rates hg).2]
  have ha : area2 (x startQ) (y (body g hg) startQ) = 1836^2 := by
    simp only [area2,x,y,rightGap,body,startQ,Scalene.xy,← real_inner_self_eq_norm_sq,
      PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
    norm_num
  rw [ha,sqrt_sq (by norm_num)]
  norm_num

end Growing

end ThreeBody.Release
