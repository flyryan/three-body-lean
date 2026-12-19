module

public import Four.Moving

/-! A single fixed, nonzero affine dependency suffices on four labels. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F} {q : Row Label F} {c : Label → F}

theorem Depend.chart (g : Depend D q c) (nz : ∃ t, c t ≠ 0) (w : Wide q) :
    ∃ x y a b, Chart D q x y a b := by
  obtain ⟨i,j,k,l,h,d⟩ := w.ordered
  have eq := g.relative i
  rw [h.sum,sub_self,smul_zero,zero_add] at eq
  have non : c l ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at eq
    obtain ⟨a,b⟩ := independent d eq
    have t := g.balance
    rw [h.sum,e,a,b,add_zero,add_zero,add_zero] at t
    obtain ⟨r,u⟩ := nz
    apply u
    rcases h.cases r with p|p|p|p <;> rw [p] <;> assumption
  let v (r s : Label) := if r=s then (1:F) else if r=l then -(c s/c l) else 0
  have fix (r s) : v r s ∈ still D := by
    unfold v
    split
    · exact (still D).one_mem
    split
    · exact (still D).neg_mem ((still D).div_mem (g.fixed _) (g.fixed _))
    exact (still D).zero_mem
  refine ⟨_,_,_,_,chart_from_point (o:=q i) d (fun r => fix r j) (fun r => fix r k) ?_⟩
  intro r
  rcases h.cases r with e|e|e|e
  · simp [v,e,h.ij,h.ik,h.il]
  · simp [v,e,h.jk,h.jl]
  · simp [v,e,h.jk.symm,h.kl]
  simp only [e,v,h.jl.symm,h.kl.symm,ite_false,ite_true]
  have p := congrArg (fun z => (c l)⁻¹ • z) eq
  simp only [smul_add,inv_smul_smul₀ non,smul_zero,smul_smul] at p
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm (c j),mul_comm (c k)]
  rw [←add_assoc,add_eq_zero_iff_eq_neg] at p
  rw [←neg_neg (q l-q i),←p]
  module

theorem Chart.flat {ι : Type} {q : Row ι F} {x y : V F} {a b : ι → F}
    (s : Chart D q x y a b) (i j k l) :
    ((q j-q i) ⨯₃ (q k-q i)) ⬝ᵥ (q l-q i) = 0 := by
  rw [s.repr,s.repr k,s.repr l,chart_cross,smul_dotProduct,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dot_normal,dot_normal',smul_zero,smul_zero,
    zero_add,smul_zero]

end Four
