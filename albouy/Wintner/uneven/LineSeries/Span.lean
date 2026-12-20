module

public import LineSeries.Reflect
public import LineSeries.Realize

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {μ X : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F} {d : Seed A}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)
local notation "deg" => (prime (FieldAt A))

lemma frame_line (W : Vec ℝ) (h0 : W 0=0)
    (h : bracket X₀ T₀ W=0) :
    W=(W 1/2) • X₀ + (W 2-j₂*(W 1/2)) • T₀ := by
  rw [bracket_eq] at h
  simp [sites,EqualStep.shape,h0] at h
  funext i
  fin_cases i <;> simp [sites,EqualStep.shape,h0] <;> first | ring1 | linear_combination h/2

lemma frame_cross (s : GridAt A μ X₀ l)
    (hb : Red A b b') (ht : Red A t t')
    (h : b=0 ∨ bend X₀ T₀ (gravity μ X₀)=0) :
    ∃ r u:A, gravity μ X₀ (b • T₀) = A.subtype r • X₀ + A.subtype u • (b • T₀) := by
  rcases h with h|h
  · rw [h,zero_smul,map_zero]
    exact ⟨0,0,by simp⟩
  · let W:=gravity μ X₀ T₀
    have j := s.M (Image.shape_at Red.one ht)
    have u := (j 1).div (Red.nat 2) (by decide)
    have k : Red A j₂ (grid 2) := s.atX 2
    obtain ⟨r,hr,-⟩:=hb.mul u
    obtain ⟨v,hv,-⟩:=(j 2).sub (k.mul u)
    refine ⟨r,v,?_⟩
    have g := frame_line (j₂:=j₂) (j₃:=j₃) (t:=t) W (act_fix ..) h
    rw [map_smul,hr,hv]
    change b • W = (b*(W 1/2)) • X₀ + (W 2-j₂*(W 1/2)) • (b • T₀)
    calc
      _ = b • ((W 1/2) • X₀ + (W 2-j₂*(W 1/2)) • T₀) := congrArg (b • ·) g
      _ = _ := by module

lemma frame_real (s : GridAt A μ X₀ l) (bal : Balanced μ j₂ j₃ l)
    (hb : Red A b b') (ht : Red A t t')
    (h : b=0 ∨ (b=1/2 ∧ p=0 ∧ bend X₀ T₀ (gravity μ X₀)=0))
    (g : d.map A.subtype=template μ X₀ (baseEdges X₀) l b t p) :
    Frame d (b=0) := by
  apply reflect A.subtype (fun _ _ h=>Subtype.ext h) g
  · intro i j hij
    change ((diff X₀ i j)^2)⁻¹ * _=1
    exact inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (s.order.injective.ne hij.symm)))
  · obtain ⟨r,e,-⟩:=s.atL.neg
    exact ⟨r,by rw [e];exact bal.grav⟩
  · exact frame_cross s hb ht (h.imp_right (fun v=>v.2.2))
  · intro g
    change b • T₀=0
    rw [g,zero_smul]
  · intro n
    obtain ⟨e,i,-⟩:=h.resolve_left n
    change p • X₀ + T₀ = (2:ℝ) • (b • T₀)
    rw [e,i,zero_smul,zero_add,←mul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

end LineSeries
