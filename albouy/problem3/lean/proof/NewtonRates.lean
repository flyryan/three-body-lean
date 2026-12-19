import DetermineAction

/-! The force has the required rate, so the full bracket with Newton
vanishes up to a single time rescaling. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
namespace Transformation
variable {m : Data} {δ : ℝ → ℝ} {α s t : ℝ} {a : V ℝ} {D : Phase → Phase}
    (k : m.Transformation δ α s t a D)
include k
lemma force (u : Edge → ℝ) (d : ∀ e, Rate δ (-α) (u e)) (e) :
    Moves D (sc (2*t-s)) (sc ∘ a) (m.forcePart u e) := by
  have h := (k.action.scale (k.param.coupling e)).prod k.law ((k.action.inverse e).cube k.law)
  have l := (k.action.scale (d e)).prod k.law h
  have r := l.to_vector k.law (k.action.moves_q e)
  rw [forcePart,weight,map_mul (C : domain →+* Phase),map_pow]
  apply r.shift
  simp only [map_sub,map_mul,map_ofNat,map_add,map_neg]
  ring
lemma combine (u : Edge → ℝ) (d : ∀ e, Rate δ (-α) (u e)) :
    Moves D (sc (2*t-s)) (sc ∘ a) (m.total u) :=
  (((k.force u d .x).add k.law (k.force u d .y)).add k.law (k.force u d .z)).neg k.law

lemma acc (e) : Moves D (sc (2*t-s)) (sc ∘ a) (m.derivative ∘ edgeV e) := by
  have x := k.combine _ k.param.cl
  have y := k.combine _ k.param.cr
  rw [←m.force_left] at x
  rw [←m.force_right] at y
  cases e
  · exact x
  · exact y
  · rw [show edgeV .z=edgeV .x+edgeV .y from rfl,dif_add m.law];exact x.add k.law y

omit k in
lemma step (b : ℝ) (x : V Phase) (u : Moves D (sc b) (sc ∘ a) x)
    (v : Moves D (sc (b+(t-s))) (sc ∘ a) (m.derivative ∘ x)) (i) :
    bracket D m.derivative (x i)=sc (t-s)*m.derivative (x i) := by
  have f := congrFun v i
  have g := congrFun (show m.derivative ∘ (D ∘ x)=turn (sc b) (sc ∘ a) (m.derivative ∘ x)
    from by rw [u,turn_dif m.law (m.dsc _) (m.dvec _)]) i
  change D (m.derivative (x i))=_ at f
  change m.derivative (D (x i))=_ at g
  rw [bracket,f,g]
  simp only [turn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_add]
  ring

lemma on_q (i) : bracket D m.derivative (position i)=sc (t-s)*m.derivative (position i) := by
  have u (e) : Moves D (sc (s+(t-s))) (sc ∘ a) (m.derivative ∘ edgeP e) := by
    rw [m.dpos,show s+(t-s)=t by ring]
    exact k.action.moves_v e
  cases i with
  | inl i => exact step (m:=m) (t:=t) (s:=s) s _ (k.action.moves_q .x) (u .x) i
  | inr i => exact step (m:=m) (t:=t) (s:=s) s _ (k.action.moves_q .y) (u .y) i

lemma on_v (i) : bracket D m.derivative (velocity i)=sc (t-s)*m.derivative (velocity i) := by
  have u (e) : Moves D (sc (t+(t-s))) (sc ∘ a) (m.derivative ∘ edgeV e) := by
    rw [show t+(t-s)=2*t-s by ring]
    exact k.acc e
  cases i with
  | inl i => exact step (m:=m) (t:=t) (s:=s) t _ (k.action.moves_v .x) (u .x) i
  | inr i => exact step (m:=m) (t:=t) (s:=s) t _ (k.action.moves_v .y) (u .y) i

lemma commutes (f) : D (m.derivative f)=m.derivative (D f)+sc (t-s)*m.derivative f := by
  have d := (law_bracket k.law m.law).minus (m.law.scale (sc (t-s)))
  have c (r) : bracket D m.derivative (sc r)-sc (t-s)*m.derivative (sc r)=0 := by
    rw [bracket,m.dsc,k.action.real,m.dsc,k.law.zero,mul_zero,sub_zero,sub_zero]
  have e := determined d c (fun i => sub_eq_zero.mpr (k.on_q i))
    (fun i => sub_eq_zero.mpr (k.on_v i)) f
  exact sub_eq_zero.mp (by unfold bracket at e;linear_combination e)
end Transformation
end
end Three.RealPhase.Data
