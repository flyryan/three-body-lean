import DoubleFree

/-! The ordinary positive radicals at s and 2s in the same germ field. -/
namespace Three.DoubleAlong
noncomputable section
open Filter ExitLift ExitAlphabet ExitWave ExitGerm ExitAlong DoubleClock DoubleFinite
open RealPhase (Point)
open Outward.Example ExitPlane ExitLine
variable {ι : Type} [Fintype ι] {v : Point} {Z : Edge → ℝ}

def roots (v : Point) (d : Bool) (e : Edge) :=
  put (fun s => radius v (offset m v 1) (rate d*s) e)

lemma dates_real (p : Scalene v) : dates k time (roots v) (diagram v) := by
  intro d
  refine ⟨fun e => nz (f:=fun s => radius v (offset m v 1) (rate d*s) e)
    (Eventually.of_forall fun s => no_hit p m one_ne_zero _ e),?_,?_⟩
  · intro e
    simp only [ExitPulse.normSq,sq]
    apply equals (f:=fun s => radius v (offset m v 1) (rate d*s) e*
      radius v (offset m v 1) (rate d*s) e)
      (g:=fun s => (rate d*s+(diagram v).pos e)*(rate d*s+(diagram v).pos e)+
        (diagram v).heights e)
    apply Eventually.of_forall
    intro s
    have h := ExitLine.identity p (offset m v 1) (rate d*s) e
    rw [ExitSpinPlane.sq p] at h
    simpa only [ExitPulse.normSq,sq,diagram,ExitSpinWeights.chart,ExitTable.Diagram.heights] using h
  exact fun e => sq_pos_of_ne_zero (ExitSpinPlane.live p m e)

def read (v : Point) (X : Expr) (s : ℝ) :=
  run idR s (radius v (offset m v 1) s) (diagram v).pos X

lemma reading (v : Point) (d : Bool) (X : Expr) :
    atDate k time (roots v) v d X = put (fun s => read v X (rate d*s)) := by
  induction X using MvPolynomial.induction_on with
  | C c => rw [atDate,run_C];simp only [read,run_C];rfl
  | add a b h j =>
    rw [map_add,h,j]
    simp only [read,map_add]
    rfl
  | mul_X a j h =>
    rw [map_mul,h,atDate,run_X]
    rcases j with ⟨e,l⟩
    fin_cases l <;> simp only [read,map_mul,run_X,input,div_eq_mul_inv,pow_succ,pow_zero] <;> rfl

lemma late (d : Bool) : Tendsto (fun s : ℝ => rate d*s) atTop atTop :=
  tendsto_id.const_mul_atTop (pos d)

lemma compose {F : ℝ → ℝ} {X : Expr} (h : ExitGerm.along F (read v X)) (d : Bool) :
    ExitGerm.along (fun s => F (rate d*s)) (fun s => rate d * read v X (rate d*s)) := by
  filter_upwards [(late d).eventually h] with s y
  have t : HasDerivAt (fun u : ℝ => rate d*u) (rate d) s := by
    simpa using (hasDerivAt_id' s).const_mul (rate d)
  rw [mul_comm (rate d) (read ..)]
  exact HasDerivAt.comp s y t

def samples (G : Bool → ι → ℝ → ℝ) (H : ι → ℝ → ℝ) (s : ℝ) : Index ι → ℝ
  | .inl j => G true j (rate true*s)+G false j (rate false*s)
  | .inr (d,j) => H j (rate d*s)

theorem free (A : Panel ι v Z) (p : Scalene v) (b : DoubleBands.Bounds v)
    (zero : tri Z=0) (live : Z≠0) {G : Bool → ι → ℝ → ℝ} {H : ι → ℝ → ℝ}
    (l : ∀ d j,ExitGerm.along (G d j) (read v (low A d j)))
    (u : ∀ j,ExitGerm.along (H j) (read v (high A j))) : ExitAlong.free (samples G H) := by
  obtain ⟨D,ck,t⟩ := ExitGerm.extend
  have h (j) : D (vector (samples G H) j)=value A k time (roots v) j := by
    rcases j with j|⟨d,j⟩
    · rw [value,Fintype.sum_bool,reading,reading]
      have y := compose (l true j) true
      have z := compose (l false j) false
      exact t (f:=fun s => samples G H s (.inl j))
        (g:=fun s => rate true*read v (low A true j) (rate true*s)+
          rate false*read v (low A false j) (rate false*s))
        (by filter_upwards [y,z] with s f g;exact f.add g)
    rw [value,reading]
    exact t (compose (u j) d)
  intro f y
  apply DoubleFree.injective A p b zero live ck (dates_real p) h
  rw [map_zero,ExitAlong.test]
  exact equals (g:=0) y

end
end Three.DoubleAlong
