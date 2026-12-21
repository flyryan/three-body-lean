module

public import LineGram.Ordered

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {m X Y : Col} {l : ℝ}

lemma vary_mass (m U : Col) (k : Pairs ℝ) (r : ℝ) :
    act (r • m) k U=r • act m k U := by
  have a (i : Label) : accel (r • m) k U i=r*accel m k U i := by
    simp only [accel,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  funext i
  rw [act_entry,Pi.smul_apply,smul_eq_mul,act_entry,a,a,mul_sub]

lemma weighted (g : gravity m X X=(-l) • X) (n : l≠0) :
    gravity (l⁻¹ • m) X X= -X := by
  unfold gravity at g ⊢
  rw [vary_mass,g,smul_smul,mul_neg,inv_mul_cancel₀ n,neg_one_smul]

lemma bend_add (g : gravity m X X=(-l) • X) (Y : Col) (p : ℝ) :
    bracket X (p • X+Y) (gravity (l⁻¹ • m) X (p • X+Y))=
      l⁻¹ * LineGuard.bend X Y (gravity m X) := by
  unfold gravity at g ⊢
  rw [vary_mass,bracket_scale₃,bracket_add₂,bracket_scale₂,bracket_same,mul_zero,zero_add]
  rw [LineGuard.bend,map_add,map_smul,g,bracket_add₃,bracket_scale₃,bracket_scale₃,
    swapped,mul_zero,mul_zero,zero_add]

lemma vanish (g : gravity m X X=(-l) • X) (d : LineGuard.bend X Y (gravity m X)≠0) :
    let U:=LineZero.pitch m X Y • X+Y
    bracket X U (pair (l⁻¹ • m) X U U)=0 := by
  let p:=LineZero.pitch m X Y
  have r : p*LineGuard.bend X Y (gravity m X)= -4*LineGuard.knot X Y (pair m X) :=
    div_mul_cancel₀ _ d
  change bracket X (p • X+Y) (act (l⁻¹ • m) (tilt X (p • X+Y)) (p • X+Y))=0
  rw [vary_mass,bracket_scale₃,bracket_add₂,bracket_scale₂,bracket_same,mul_zero,zero_add]
  apply mul_eq_zero_of_right
  change bracket X Y (pair m X (p • X+Y) (p • X+Y))=0
  rw [square_translate,g,bracket_add₃,bracket_add₃,bracket_scale₃,bracket_scale₃,
    bracket_scale₃,swapped]
  unfold LineGuard.knot LineGuard.bend at r
  linear_combination 2*r

end

end LineFibre
