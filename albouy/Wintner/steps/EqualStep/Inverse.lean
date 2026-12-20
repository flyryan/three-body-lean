module

public import EqualStep.Columns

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

variable {A : Row ι ps} {J : ι → ι → ps}

def Radii (q : ℝ→Row ι ℝ) (J : ι → ι → ps) :=
  ∀ i j, Series (fun t => (len (q t j-q t i))⁻¹^3) (J i j)

variable [Fintype ι] (hc : Central m I q v u b ν)
include hc

lemma Central.length (o i j : ι) (c : ℝ) (n : ℕ) :
    Tracked n (fun t => (len (reading ν c q o t j-reading ν c q o t i))⁻¹^3)
      ((len (u j-u i))⁻¹^3) := by
  have e := track_term (fun _ : ι => 1) (q:=reading ν c q o) (n:=n)
    (fun d k => ⟨hc.all o c _ d k,hc.tend o d k c⟩) (rel_apart hc.away o) i j
  simpa only [one_mul,rel_sub] using e

lemma Central.radii (o : ι) (c : ℝ) : ∃ J, Radii (reading ν c q o) J := by
  have e i j := assemble (fun n => (hc.length o i j c n).regular)
  choose J z using e
  exact ⟨J,z⟩

lemma Central.first (d : Radii (reading ν c q o) J) (i j : ι) :
    cf 0 (J i j)=(len (u j-u i))⁻¹^3 :=
  (d i j 0).first (hc.length o i j c 0).lim

omit hc [Fintype ι] in
lemma Records.sq (r : Records q A) (l : Ortho x y z) (i j : ι) :
    Series (fun t => len (q t j-q t i)^2)
      ((project A x j-project A x i)^2+(project A y j-project A y i)^2+
          (project A z j-project A z i)^2) := by
  have u := (((r.side x i j).pow 2).add ((r.side y i j).pow 2)).add ((r.side z i j).pow 2)
  exact u.congr (Eventually.of_forall fun t => by simpa only [pow_two] using Strait.norm_identity l (q t j-q t i))

def dist (P B D : ι→ps) (i j : ι) :=
  (P j-P i)^2+(B j-B i)^2+(D j-D i)^2

lemma Central.inverse (r : Records (reading ν c q o) A) (d : Radii (reading ν c q o) J)
    (l : Ortho x y z) (e : i ≠ j) :
    (J i j)^2 * (dist (project A x) (project A y) (project A z) i j)^3 = 1 := by
  have v := ((d i j).pow 2).mul ((r.sq l i j).pow 3)
  have g := (len_pos (sub_ne_zero.mpr (hc.away j i e.symm))).ne'
  have z₀ := (hc.length o i j c 0).lim.eventually_ne
    (pow_ne_zero 3 (inv_ne_zero g))
  have s : Series (fun _ => (1:ℝ)) (1:ps) := by simpa using const 1
  refine v.eq (s.congr ?_)
  filter_upwards [z₀] with a ha
  have e₀ : len (reading ν c q o a j-reading ν c q o a i)≠0 :=
    fun u => ha (by simp [u])
  field_simp

end EqualStep
