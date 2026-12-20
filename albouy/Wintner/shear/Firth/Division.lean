module

public import Firth.Offset

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}

lemma converse (a : Echo f₁ U) (r : ℝ) (e : ∀ᶠ t in atTop, f₁ t = r) (v : ℝ) :
    U v=pc r := congrFun ((a.congr e).same (echo_const r)) v

lemma Weights.start (h : Separate m I q v u) (a : Line x u) (b : x ⬝ᵥ x=1)
    (w : Weights q (axis u o x) jj)
    (s : ℝ) (i j : ι) (hij : i≠j) :
    atₚ 0 (jj s i j)=1 := by
  have k := known_term (fun j => |axis u o x j-axis u o x i|^3) (h.positions 0) h.away i j
  rw [(w i j).init k.lim,axis_diff,sub_dotProduct,a j i,scaled_len,
    show len x=1 by rw [len,root_real,b,Real.sqrt_one],mul_one]
  have d := sub_ne_zero.mpr ((a.inject h.away).ne hij.symm)
  simp only [Beam.angle] at d ⊢
  field_simp

lemma actual_norm (h₀ : Separate m I q v u) (h : Ortho x y z) (w : Function.Injective X)
    (a : Image (atScale q) o x pp) (b : Image q o y bb) (d : Image q o z dd)
    (e : Weights q X jj) (s : ℝ) (i j : ι) (hij : i≠j) :
    distSeries X (pp s) (bb s) (dd s) i j ^ 3 * jj s i j ^ 2=1 := by
  have l := sound_echo a X i j
  have u₁ := sound_echo b.shift X i j
  have u₂ := sound_echo d.shift X i j
  have k := (((((l.mul l).add (u₁.mul u₁)).add (u₂.mul u₂)).pow 3).mul ((e i j).pow 2))
  rw [← map_one pc]
  refine converse k 1 ?_ s
  filter_upwards [h₀.late,eventually_gt_atTop (0:ℝ)] with t ht p
  have y₁ : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) :=
    (smul_sub t⁻¹ (q t j) (q t i)).symm
  have y₂ : atScale q t j-atScale q t i≠0 := y₁.trans_ne
    (smul_ne_zero (inv_ne_zero p.ne') (sub_ne_zero.mpr (h₀.run.apart _ ht j i hij.symm)))
  have r := ratio (X j-X i) (len (atScale q t j-atScale q t i))
    (sub_ne_zero.mpr (w.ne hij.symm)) (len_pos y₂).ne'
  rw [←norm_identity h] at r
  simp only [sound,cube]
  convert r using 1
  ring

omit [Fintype ι] in
lemma Image.cut (h : Image q o x pp) (σ : Label→ι) (i : Idx) :
    Echo (fun t => Horizon.row (q t ∘ σ) x i) (fun z => Beam.cut σ (pp z) i) := by
  have f := (h (σ i.succ)).sub (h (σ 0))
  simp only [axis_diff] at f
  simp only [row_entry,Function.comp_apply]
  exact f

lemma tri_echo {u v w : ℝ→V ℝ} {a b c : ℝ→V ps}
    (e : ∀ i,Echo (fun s=>u s i) (fun z=>a z i))
    (d : ∀ i,Echo (fun s=>v s i) (fun z=>b z i))
    (f : ∀ i,Echo (fun s=>w s i) (fun z=>c z i)) :
    Echo (fun s=>tri (u s) (v s) (w s)) (fun z=>tri (a z) (b z) (c z)) := by
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val]
  refine (((e 0).mul ?_).add ((e 1).mul ?_)).add ((e 2).mul ?_)
  · exact ((d 1).mul (f 2)).sub ((d 2).mul (f 1))
  · exact ((d 2).mul (f 0)).sub ((d 0).mul (f 2))
  exact ((d 0).mul (f 1)).sub ((d 1).mul (f 0))

omit [Fintype ι] in
lemma actual_flat (f : ∀ᶠ r in atTop,leanOn (q r))
    (a : Image (atScale q) o x pp) (b : Image q o y bb) (d : Image q o z dd)
    (s : ℝ) (σ : Label→ι) :
    tri (Beam.cut σ (pp s)) (Beam.cut σ (bb s)) (Beam.cut σ (dd s))=0 := by
  have e := tri_echo (u:=fun r=>Horizon.row (atScale q r ∘ σ) x)
    (v:=fun r=>Horizon.row (atScale q r ∘ σ) y) (w:=fun r=>Horizon.row (atScale q r ∘ σ) z)
    (a:=fun s=>Beam.cut σ (pp s)) (b:=fun s=>Beam.cut σ (bump (bb s)))
    (c:=fun s=>Beam.cut σ (bump (dd s)))
    (a.cut σ) (b.shift.cut σ) (d.shift.cut σ)
  have g : ∀ᶠ t in atTop, leanOn (atScale q t) := by
    filter_upwards [f] with t ht
    obtain ⟨n,h,r⟩ := ht
    refine ⟨n,h,fun i j=>?_⟩
    rw [show atScale q t i-atScale q t j=t⁻¹ • (q t i-q t j) from (smul_sub t⁻¹ (q t i) (q t j)).symm,
      smul_dotProduct,r,smul_zero]
  have z₁ := converse e 0 (g.mono fun _ k => (k.slice σ).vanish x y z) s
  rw [cut_bump,cut_bump,tri_mul₂,tri_mul₃,map_zero] at z₁
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z₁).resolve_left PowerSeries.X_ne_zero)).resolve_left
    PowerSeries.X_ne_zero

end Firth
