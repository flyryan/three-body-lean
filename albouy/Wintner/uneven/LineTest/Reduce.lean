module

public import LinePack.Physical
public import StepTest.Verdict

@[expose] public section
namespace LineTest
open Set Filter Topology Horizon Tilt Four Compass Survey LineGuard
open scoped Matrix
variable {x : Input} {f : Label→Label} {u : Row Label ℝ} {G l : ℝ}
  {a b c d : ℚ} {I : Set ℝ} {q v : ℝ→Row Label ℝ}

/-- Reduction of a rational number with denominator prime to 67. -/
def near (a : ℚ) (r : F) : Bool :=
  decide ((a.den:F) ≠ 0 ∧ (a.num:F)=r*(a.den:F))

theorem reduced {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {r : F}
    (k : near a r=true) : Red A (a:ℝ) r := by
  obtain ⟨n,m⟩ := of_decide_eq_true k
  have h : Red A (a.num:ℝ) a.num := by
    unfold Red; rw [map_intCast];exact Over.int _
  have w := h.div (.nat a.den) n
  rwa [←Rat.cast_def, (div_eq_iff n).mpr m] at w

/-- Normalized effective masses do not depend on gravity. -/
def scaled (m : Label→ℚ) (i : Label) := 195*m i/m 0

lemma normalize (g : G≠0) (m : Label→ℚ) (h : m 0≠0) :
    mass (fun i=>G*(m i:ℝ))=fun i=>(scaled m i:ℝ) := by
  have n : (m 0:ℝ)≠0:=by exact_mod_cast h
  funext i
  rw [mass,factor,scaled]
  push_cast
  field_simp

/-- Half the difference of the first two normalized accelerations. -/
def multiplier (m : Label→ℚ) (a b : ℚ) :=
  (scaled m 1/4+scaled m 2/a^2+scaled m 3/b^2+195/4
   -scaled m 2/(a-2)^2-scaled m 3/(b-2)^2)/2

lemma central_rate (m : Label→ℚ)
    (h : Centrality (a:ℝ) (b:ℝ) l 195 (scaled m 1) (scaled m 2) (scaled m 3)) :
    (multiplier m a b:ℝ)=l := by
  rw [multiplier]
  push_cast
  linear_combination -h.row1/2

theorem chart (g : G≠0) (m : Label→ℚ) (j : m 0≠0)
    (ha : 2<a) (hb : a<b)
    (ra : near a 3=true) (rb : near b 6=true) (rk : near (multiplier m a b) 8=true)
    (h : Balanced (mass (fun i=>G*(m i:ℝ))) (a:ℝ) (b:ℝ) l) :
    Chart (a:ℝ) (b:ℝ) l (mass (fun i=>G*(m i:ℝ)) 1)
      (mass (fun i=>G*(m i:ℝ)) 2) (mass (fun i=>G*(m i:ℝ)) 3) := by
  rw [normalize g m j] at h ⊢
  have eq : scaled m 0=195 := by rw [scaled]; field_simp
  have z := h.centrality (by exact_mod_cast ha) (by exact_mod_cast hb)
  rw [eq] at z
  norm_num only [Rat.cast_ofNat] at z
  obtain ⟨A,r⟩:=one_place
  refine ⟨A,r,z.residue (reduced ra) (reduced rb) ?_⟩
  rw [←central_rate m z]
  exact reduced rk

end LineTest
