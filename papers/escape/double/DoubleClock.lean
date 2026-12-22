import DoubleFlips
import DoubleRead

/-! Six independent radical involutions over a single physical clock.
The automorphisms need only have the indicated action on the radicals. -/
namespace Three.DoubleClock
noncomputable section
open ExitLift ExitTable ExitGauge ExitTrace ExitPulse ExitAlphabet LineValue
open RealPhase Outward.Example ExitPlane ExitSpinPlane
variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra R E]
  {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s : E} {P : Diagram}
  {r : Bool → Edge → E} {v : Point} {g : ℝ}

def rate (d : Bool) : ℝ := if d then 2 else 1

lemma pos (d : Bool) : 0 < rate d := by cases d <;> norm_num [rate]

def dates (k : ℝ →+* E) (s : E) (r : Bool → Edge → E) (P : Diagram) :=
  ∀ d, Roots k (k (rate d)*s) (r d) P.pos P.heights

def turn (e : Edge) (u : Edge → E) (j : Edge) := if j=e then -u j else u j

structure Switch (R : Type) [Field R] [Algebra R E] (r : Bool → Edge → E)
    (d : Bool) (e : Edge) where
  σ : E ≃ₐ[R] E
  here : σ ∘ r d = turn e (r d)
  away : σ ∘ r (!d) = r (!d)

lemma fixed (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E) (x : K) : σ (i x)=i x := by
  obtain ⟨_,u,b⟩ := p.base
  exact b.fixed σ ⟨_,u.base x⟩

lemma time (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E) : σ s=s := by
  obtain ⟨_,u,b⟩ := p.base
  exact b.fixed σ ⟨_,u.var⟩

lemma run_move (p : ExitGauge.Frame R i D s) (σ : E ≃ₐ[R] E)
    (k : ℝ →+* K) (d : Bool) (u : Edge → E) (a : Edge → ℝ) (X : Expr) :
    σ (run (i.comp k) (i (k (rate d))*s) u a X) =
    run (i.comp k) (i (k (rate d))*s) (σ ∘ u) a X := by
  let f := σ.toAlgHom.toRingHom
  have h : f.comp (i.comp k)=i.comp k := RingHom.ext fun _ => fixed p σ _
  have t : f (i (k (rate d))*s)=i (k (rate d))*s := by
    change σ _=_
    rw [map_mul,fixed p,time p]
  exact (transport f _ _ _ _ _).trans (by rw [h,t];rfl)

local instance : Fintype Edge := ⟨{.x,.y,.z},by intro e;cases e <;> simp⟩

variable [CharZero K] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem switches (p : ExitGauge.Frame R i D s) (h : Scalene v) (b : DoubleBands.Bounds v)
    (q : dates (i.comp k) s r (ExitSpinWeights.chart m v g)) (d : Bool) (e : Edge) :
    Nonempty (Switch R r d e) := by
  let P := ExitSpinWeights.chart m v g
  let a (x : Bool × Edge) := P.pos x.2/rate x.1
  let z (x : Bool × Edge) := (P.h x.2/rate x.1)^2
  let u (x : Bool × Edge) := r x.1 x.2/i (k (rate x.1))
  have n (c : Bool) := (map_ne_zero i).mpr ((map_ne_zero k).mpr (pos c).ne')
  have f (x) : u x^2=normSq s (i (k (a x))) (i (k (z x))) := by
    rcases x with ⟨c,j⟩
    change (r c j/i (k (rate c)))^2=_
    rw [div_pow,ExitTable.square (q c)]
    simp only [normSq,a,z,map_div₀,map_pow,P,ExitHermite.radius]
    have w := n c
    field_simp
    rw [RingHom.comp_apply,mul_comm s]
  have l (x) : u x≠0 := div_ne_zero ((q _).live _) (n _)
  have sep : Function.Injective z := by
    intro x y t
    apply b.separated h.open_area
    have w := congrArg Real.sqrt t
    simp only [z,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos (pos _)] at w
    exact w
  obtain ⟨j,w,t⟩ := p.base
  obtain ⟨σ,y,H⟩ := DoubleFlips.single (l:=(d,e)) t w k f l
    (sq_pos_of_ne_zero (div_ne_zero (live h m e) (pos d).ne'))
    (fun _ ne => .inr (fun eq => ne (sep eq).symm))
  have A (c j) (ne : (c,j)≠(d,e)) : σ (r c j)=r c j := by
    have z' := H _ ne
    simp only [u,map_div₀,fixed p] at z'
    exact (div_left_inj₀ (n c)).mp z'
  refine ⟨σ,funext (fun j => ?_),funext (fun j => A _ j (by simp))⟩
  rw [Function.comp_apply,turn]
  split
  · subst j
    simp only [u,map_div₀,fixed p,←neg_div] at y
    exact (div_left_inj₀ (n d)).mp y
  rename_i ne
  exact A _ _ (fun eq => ne (congrArg Prod.snd eq))

omit [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K] in
lemma rescale (p : ExitGauge.Frame R i D s) (k : ℝ →+* K) (d : Bool) :
    ExitGauge.Frame R i (logD D (i (k (rate d))⁻¹)) (i (k (rate d))*s) := by
  simpa only [map_zero,add_zero,map_inv₀,div_inv_eq_mul,mul_comm s] using
    p.divide 0 (inv_ne_zero ((map_ne_zero k).mpr (pos d).ne'))

end
end Three.DoubleClock
