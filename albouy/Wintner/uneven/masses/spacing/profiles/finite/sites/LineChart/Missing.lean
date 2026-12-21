module

public import LineChart.Pencil

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! The residual at an exceptional direction kills every moment,
even without any assumption on the coefficients of the two quadratics. -/

namespace Frame

variable (F : Frame)

/-- Three entries of the direction lie on an affine graph. The
residual ignores a list supported on the remaining label. -/
structure Omit (t : ℝ) (i : Label) (a b : ℝ) : Prop where
  line : ∀ j, j≠i → Y t j=a*F.X j+b
  skip : ∀ x, (∀ j, j≠i → x j=0) → F.out t x=0

lemma u_ne : F.u≠0:=by have:=F.first; linarith
lemma gap_ne : F.u-2≠0:=(sub_pos.mpr F.first).ne'

def bit := F.v/F.u
def tip := (F.v-2)/(F.u-2)

lemma omit2 : F.Omit 0 2 0 0 := by
  constructor
  · intro j z
    rcases LinePencil.labels j with rfl|rfl|rfl|rfl <;> simp_all [Y,EqualStep.shape]
  · intro x h
    simp [out,high,Axes.rest,Axes.lead,h 0 (by decide),h 1 (by decide),h 3 (by decide)]

lemma omit1 : F.Omit F.bit 1 (1/F.u) 0 := by
  have:=F.u_ne
  constructor
  · intro j z
    rcases LinePencil.labels j with rfl|rfl|rfl|rfl <;>
      simp_all [Y,EqualStep.shape,X,sites,bit]
    field_simp
  · intro x h
    simp only [out,high,low,Axes.rest,Axes.lead,h 0 (by decide),h 2 (by decide),
      h 3 (by decide),bit]
    field_simp
    ring

lemma omit0 : F.Omit F.tip 0 (1/(F.u-2)) (-2/(F.u-2)) := by
  have:=F.gap_ne
  constructor
  · intro j z
    rcases LinePencil.labels j with rfl|rfl|rfl|rfl <;>
      simp_all [Y,EqualStep.shape,X,sites,tip] <;> field_simp <;> ring
  · intro x h
    simp only [out,high,low,Axes.rest,Axes.lead,h 1 (by decide),h 2 (by decide),
      h 3 (by decide),tip]
    field_simp
    ring

variable {F} {t a b : ℝ} {i : Label}

lemma Omit.cancel (d : F.Omit t i a b) {m : List4 ℝ} {l : ℝ}
    (h : Balanced m F.u F.v l) (e : m i=0) (n : ℕ) :
    F.out t (Strait.moment m F.X (Y t) n)=0 := by
  have k : ∀ j, j≠i → Strait.moment m F.X (Y t) n j + (-a^n)*LineGuard.pull F.u F.v m j=0 := by
    intro j hj
    rw [neg_mul,←sub_eq_add_neg,sub_eq_zero]
    unfold Strait.moment Strait.mean LineGuard.pull
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases u : z=i
    · simp [u,Strait.pull,e]
    by_cases v : z=j
    · simp [v,Strait.pull,X]
    have r : Beam.rel F.X (Y t) j z=a:=by
      rw [Beam.rel,d.line _ u,d.line _ hj,div_eq_iff (sub_ne_zero.mpr (F.distinct.ne v))]
      ring
    simp only [r]
    rw [mul_comm]
    rfl
  have p:=d.skip (fun j=>1*Strait.moment m F.X (Y t) n j+
      (-a^n)*LineGuard.pull F.u F.v m j) (by simpa only [one_mul] using k)
  rw [F.out_linear,F.out_const h,mul_zero,add_zero,one_mul] at p
  exact p

lemma Omit.missing (d : F.Omit t i a b) : F.N t i=0 := by
  have z : F.firstTest (fun j=>F.C i*F.B j+(-F.B i)*F.C j) t=0 :=
    d.cancel (F.central _ _) (by ring) 1
  rw [F.first_linear] at z
  unfold N H L
  linear_combination z

lemma Omit.vanish (d : F.Omit t i a b) (n : ℕ) :
    F.out t (Strait.moment (F.N t) F.X (Y t) n)=0 :=
  d.cancel (F.balanced_N t) d.missing n

end Frame

end

end LineChart
