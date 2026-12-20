import Tern.Answer

/- Independent bridge between the manuscript's limiting vector and the
   symmetry in the Lean proof. No additional hypotheses on q or v. -/
namespace IndependentLine
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor Tern
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k : ι}
  {q v : ℝ → Row ι ℝ} {m : ι → ℝ} {I : Set ℝ} {u : Row ι ℝ}

lemma axis {π:Equiv.Perm ι} {Z:V ℝ} {b:Bool} (H:Twins m u o i j k π b)
    (h:Z ⬝ᵥ Z=1) (Q:Row ι ℝ) (e:Linked π Z b Q) :
    Q i-Q o = ((Q i-Q o) ⬝ᵥ Z) • Z := by
  have r : Q i-Q o= -mirror Z (Q i-Q o) := by
    cases b
    · simpa only [H.start,H.finish,Bool.false_eq_true,ite_false,move] using e i o
    have g := e o i
    simp only [H.start,H.finish,ite_true,move] at g
    rw [←g,neg_sub]
  rw [Tilt.mirror,h,div_one] at r
  funext a
  have p := congrFun r a
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at p ⊢
  linear_combination p / 2

variable [Fintype ι] [DecidableEq ι] {G:ℝ}
    (hG:0<G) (hm:∀ l,0<m l)
    (op:IsOpen I) (conn:IsPreconnected I) (apart:∀t∈I,Four.Apart (q t))
    (dq:∀t∈I, HasDerivAt q (v t) t)
    (dv:∀t∈I,∀l,HasDerivAt (fun s=>v s l)
      (∑ r ∈ Finset.univ.erase l, ((G*m r) / (√((q t r-q t l) ⬝ᵥ (q t r-q t l)))^3)
        • (q t r - q t l)) t)
    (late:∀ᶠ t in atTop,t∈I)
    (limit:Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (oi:o≠i) (same:u i=u o)
    (all:∀ l,l=o ∨ l=i ∨ l=j ∨ l=k)
    (tri:(u j-u o) ⨯₃ (u k-u o)≠0)
    (planar:∀ᶠ t in atTop,∃ n:V ℝ,n≠0 ∧ ∀ l r,(q t l-q t r) ⬝ᵥ n=0)
include hG hm op conn apart dq dv late limit oi same all tri planar


theorem answer (moving : ¬ Four.Plane I q) :
    m j=m k ∧ ∃ (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool),
      Tendsto (Ferry.direction (Harbor.edge q o i)) atTop (𝓝 Z) ∧
      Function.Involutive π ∧ (∀ l,m (π l)=m l) ∧ π j=k ∧ π k=j ∧
      (π o=if b then i else o) ∧ (π i=if b then o else i) ∧ Z ⬝ᵥ Z=1 ∧
      ∀t∈I, Linked π Z b (q t) ∧ Linked π Z b (v t) ∧
        q t i-q t o=((q t i-q t o) ⬝ᵥ Z) • Z ∧
        v t i-v t o=((v t i-v t o) ⬝ᵥ Z) • Z := by
  have g:Quad u o i j k:=⟨oi,same,all,tri⟩
  have a:∀ᶠ t in atTop,Harbor.flat (q t):=by
    filter_upwards [planar] with t h
    obtain ⟨n,r,z⟩:=h
    exact ⟨n,r,fun l w=>by rw [dotProduct_comm,z]⟩
  have p:Skiff.Study (fun l=>G*m l) I q v u :=
    ⟨⟨Four.newton hG hm op conn apart dq dv,late,limit⟩,g.small,⟨o,j,k,tri⟩,a,moving⟩
  obtain ⟨Z,W,N,b,π,A,B,C⟩:=Tern.at_infinity g p
  obtain ⟨T,r⟩:=Tern.ray_exists p.toExterior B C A
  have L := Tern.permanent p.run r C B.weights
  have keep (l:ι):m (π l)=m l:=mul_left_cancel₀ hG.ne' (B.weights l)
  have eq:=keep k
  rw [B.right] at eq
  have d:=A.toView.line
  refine ⟨eq,π,Z,b,A.toBinary.toCompass.bearing,B.reverse,keep,B.left,B.right,B.start,B.finish,d,?_⟩
  intro t y
  obtain ⟨f,l⟩ := L t y
  exact ⟨f,l,axis B d _ f,axis B d _ l⟩

#print axioms answer
end IndependentLine
