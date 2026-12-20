module

public import EqualStep.Action

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four
variable {ι : Type} {m : ι→ℝ} {o i j : ι} {k : Idx} {x y z : V ℝ}
  {q v : ℝ→Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

open Beam Strait
variable {A : Row ι ps}

lemma tri_series {u v w : ℝ→V ℝ} {a b c : V ps}
    (e : ∀ i,Series (fun t=>u t i) (a i))
    (d : ∀ i,Series (fun t=>v t i) (b i))
    (f : ∀ i,Series (fun t=>w t i) (c i)) :
    Series (fun t=>tri (u t) (v t) (w t)) (tri a b c) := by
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val]
  refine (((e 0).mul ?_).add ((e 1).mul ?_)).add ((e 2).mul ?_)
  · exact ((d 1).mul (f 2)).sub ((d 2).mul (f 1))
  · exact ((d 2).mul (f 0)).sub ((d 0).mul (f 2))
  exact ((d 0).mul (f 1)).sub ((d 1).mul (f 0))

lemma Records.plane (a : Records q A) (e : ∀ᶠ t in atTop, leanOn (q t))
    (σ : Label→ι) (x y z : V ℝ) :
    tri (Beam.cut σ (project A x)) (Beam.cut σ (project A y))
      (Beam.cut σ (project A z))=0 := by
  have r (n : V ℝ) (i : Idx) :
      Series (fun t=>Horizon.row (q t ∘ σ) n i) (Beam.cut σ (project A n) i) :=
    a.side n _ _
  have g := tri_series (u:=fun t=>Horizon.row (q t ∘ σ) x)
    (v:=fun t=>Horizon.row (q t ∘ σ) y) (w:=fun t=>Horizon.row (q t ∘ σ) z) (r x) (r y) (r z)
  have j : Series (fun _ => (0:ℝ)) 0 := by simpa using const 0
  refine g.eq (j.congr ?_)
  filter_upwards [e] with t h
  obtain ⟨n,b,d⟩ := h
  have l : Flat (q t ∘ σ) := ⟨n,b,fun i j => d _ _⟩
  exact (l.vanish x y z).symm

lemma reading_flat (e : ∀ᶠ t in atTop, leanOn (q t)) (a : 0<ν) (o : ι) (c : ℝ) :
    ∀ᶠ t in atTop, leanOn (reading ν c q o t) := by
  filter_upwards [(clock_limit (c:=c) a).eventually e] with t h
  obtain ⟨n,b,d⟩ := h
  refine ⟨n,b,fun i j => ?_⟩
  simp only [reading,Pi.smul_apply,←smul_sub,rel_sub,smul_dotProduct,d,smul_zero]

variable [Fintype ι] {J : ι→ι→ps}
def shiftTerm (ν c : ℝ) (u b : Row ι ℝ) (o : ι) (x : V ℝ) (i : ι) :=
  axis b o x i+(2*ν+c)*axis u o x i

lemma Central.columns (hc : Central m I q v u b ν) (o : ι) (c : ℝ)
    (a : Records (reading ν c q o) A) (d : Radii (reading ν c q o) J) (x : V ℝ) :
    Table m o ν J (axis u o x) (shiftTerm ν c u b o x) (project A x) := by
  obtain ⟨E,r⟩ := hc.second o c
  exact ⟨fun i => (hc.initial a r i x).1,fun i => (hc.initial a r i x).2,
    fun i _ w => hc.step a d r x i w⟩

end EqualStep
