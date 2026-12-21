module

public import LineZero.Exclude

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep LineBasis

open LinePencil
local notation "X₀" => (sites u v)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)

def unit (δ t : ℝ) := if δ=0 then t else δ

def point (δ t : ℝ) := (δ/unit δ t,t/unit δ t)

lemma unit_ne {δ : ℝ} (e : δ≠0 ∨ t≠0) : unit δ t≠0 := by
  unfold unit
  split
  · exact e.resolve_left (not_not.mpr ‹δ=0›)
  assumption

lemma cubic (a b c d : ℝ) :
    LineSpan.AtMost 3 (fun t=>fan3 a b c d 1 t) d := by
  have r:=(LineSpan.AtMost.quadratic d ((b+c)/2-a) ((b-c)/2-d)).times
    LineSpan.AtMost.linear
  have h:=r.plus (LineSpan.AtMost.const 3 a)
  rw [show d*1+(if (3:ℕ)=0 then a else 0)=d by norm_num] at h
  have e : (fun x=> (d*x^2+((b+c)/2-a)*x+((b-c)/2-d))*id x+a) =
      (fun x=>fan3 a b c d 1 x):= by
    funext x
    unfold fan3
    simp only [id]
    ring
  rw [←e]
  exact h

lemma projective {a b c d : ℝ} (h : ∃ y,fan3 a b c d 1 y≠0) :
    ∃ S : Finset (ℝ×ℝ),S.card≤3 ∧
      ∀ i j,i≠0 ∨ j≠0 → fan3 a b c d i j=0 → point i j∈S := by
  obtain ⟨P,i,o,e⟩:=cubic a b c d
  change ∀ x,P.eval x=fan3 a b c d 1 x at e
  have u:P≠0:=by
    obtain ⟨y,z⟩:=h
    intro w
    apply z
    rw [←e,w,Polynomial.eval_zero]
  let T:=P.roots.toFinset.image (fun y=>((1:ℝ),y))
  have g:T.card≤P.natDegree:=Finset.card_image_le.trans
    (P.roots.toFinset_card_le.trans (Polynomial.card_roots' P))
  refine ⟨if d=0 then insert (0,1) T else T,?_,?_⟩
  · split
    · have n : P.natDegree≠3:=by
        intro x
        apply Polynomial.leadingCoeff_ne_zero.mpr u
        rw [Polynomial.leadingCoeff,x,o,‹d=0›]
      exact (Finset.card_insert_le ..).trans (by omega)
    exact g.trans i
  intro y z k f
  by_cases t:y=0
  · subst y
    have j:=k.resolve_left (not_not.mpr rfl)
    simp only [fan3,zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (2:ℕ)≠0),
      mul_zero,zero_mul,zero_add] at f
    have w:=(mul_eq_zero.mp f).resolve_right (pow_ne_zero 3 j)
    simp [w,point,unit,j]
  have x : P.IsRoot (z/y):=by
    rw [Polynomial.IsRoot.def,e]
    unfold fan3 at f ⊢
    field_simp
    linear_combination 2*f
  have r:point y z∈T:=Finset.mem_image.mpr ⟨z/y,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots u).mpr x),by simp [point,unit,t]⟩
  split
  · exact Finset.mem_insert_of_mem r
  exact r

theorem three (a : 2<u) (b : u<v) (d : 2≤v-u) (p : ∀ i,0<m i)
    (np : ¬LineCensus.PairedOrder m) (h : Balanced m u v l) :
    ∃ S : Finset (ℝ×ℝ),S.card≤3 ∧ ∀ α δ t x g,
      Family m u v l α 0 δ t x g → point δ t∈S := by
  obtain ⟨t,z⟩:=nontrivial a b d p np h
  rw [obs_interp] at z
  obtain ⟨S,i,j⟩:=projective ⟨t,z⟩
  refine ⟨S,i,fun _ _ _ _ _ f=>j _ _ f.depth ?_⟩
  exact obs_interp.symm.trans ((f.low h).2.2 rfl)

end LineZero
