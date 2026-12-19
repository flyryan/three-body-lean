import NullFrame

/-! Recovering the rational response of an individual pair from the
three terms of Newton's potential. All fields have characteristic zero. -/
namespace Three.ZPlane
noncomputable section
variable {R E : Type*} [CommRing R] [Field E] {ι : R →+* E}
  {D : E → E} {t k : E}

lemma Regular.image (r : Regular ι t k) (σ : E →+* E)
    (fix : σ t=t) (p : ∀ x∈ι.range, σ x∈ι.range) : Regular ι t (σ k) := by
  obtain ⟨a,h⟩ := r
  exact ⟨a,by simpa only [map_mul,map_pow,fix] using p _ h⟩

lemma Regular.diff (r : Regular ι t k) (d : Law D) (dt : D t=0)
    (p : ∀ x∈ι.range, D x∈ι.range) : Regular ι t (D k) := by
  obtain ⟨a,h⟩ := r
  have n : D (t^a)=0 := by
    clear h
    cases a with
    | zero => simp only [pow_zero,d.one]
    | succ a => rw [powerD d,dt,mul_zero]
  exact ⟨a,by simpa only [prodD d,n,zero_mul,zero_add] using p _ h⟩

lemma Regular.neg (r : Regular ι t k) : Regular ι t (-k) := by
  obtain ⟨a,h⟩ := r
  exact ⟨a,by simpa using ι.range.neg_mem h⟩

/-- The group action is given only by the three individual reversals.
No commutation assumption on the reversals is needed. -/
structure Action (ι : R →+* E) (D : E → E) (t : E) (ρ : Fin 3 → E) where
  law : Law D
  dt : D t=0
  rt : t∈ι.range
  closed : ∀ x∈ι.range, D x∈ι.range
  σ : Fin 3 → E →+* E
  fix : ∀ i x, x∈(track law).ratios → σ i x=x
  twice : ∀ i x, σ i (σ i x)=x
  reverse : ∀ i j, σ i (ρ j)=if i=j then -ρ j else ρ j
  move : ∀ i x, σ i (D x)=D (σ i x)
  keep : ∀ i x, x∈ι.range → σ i x∈ι.range
  descend : ∀ x, (∀ i, σ i x=x) → x∈(track law).ratios

namespace Action
variable {ρ : Fin 3 → E} (a : Action ι D t ρ) [CharZero E]
  {j : Fin 3} {v c p : E}
include a

lemma component (f : ∀ i, a.σ i v=v)
    (eq : D p=v/(ρ j)^3) : ∀ i, i≠j → a.σ i p=p := by
  intro i h
  have d : D (a.σ i p-p)=0 := by
    rw [a.law.sub,←a.move,eq,map_div₀,map_pow,f,a.reverse,ite_eq_right h,sub_self]
  have b := a.fix i _ ((track a.law).fixed_ratio (x:=a.σ i p-p) d)
  rw [map_sub,a.twice] at b
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination -b

lemma isolate (f : ∀ i, a.σ i v=v)
    (h : D k-a.σ j (D k)=v/(ρ j)^3) :
    ρ j*(k-a.σ j k)∈(track a.law).ratios := by
  have e : D (k-a.σ j k)=v/(ρ j)^3 := by rw [a.law.sub,←a.move,h]
  have z := a.component f e
  apply a.descend
  intro i
  rw [map_mul,a.reverse]
  split
  · subst i
    rw [map_sub,a.twice];ring
  · rw [z i (by assumption)]


lemma response {x y u w κ f : E}
    (dx : D x=u) (dy : D y=w) (sq : ρ j*ρ j=x*y)
    (nr : ρ j≠0) (km : κ⁻¹∈ι.range) (rn : ρ j∈ι.range)
    (nk : κ≠0) (dk : D κ=0) (a2 : (2:E)⁻¹∈ι.range)
    (reg : Regular ι t k) (fv : ∀ i, a.σ i (2*κ*f)=2*κ*f)
    (h : D k-a.σ j (D k)=2*κ*f/(ρ j)^3) :
    ∃ p∈(track a.law).ratios, 2*(x*y)*D p-(u*y+w*x)*p=2*f ∧
      Regular ι t (D p) := by
  let b := k-a.σ j k
  let c := 2*κ
  have nc : c≠0 := mul_ne_zero (by norm_num) nk
  have dc : D c=0 := by rw [show c=2*κ from rfl,prodD a.law,two a.law,dk];ring
  have db : (ρ j)^3*D b=2*κ*f := by
    rw [show b=k-a.σ j k from rfl,a.law.sub,←a.move,h,
      mul_div_cancel₀ _ (pow_ne_zero _ nr)]
  have sm : ρ j*b∈(track a.law).ratios := a.isolate fv h
  have st : a.σ j t=t := a.fix _ _ ((track a.law).fixed_ratio (x:=t) a.dt)
  have sr : Regular ι t b := by
    unfold b
    rw [sub_eq_add_neg]
    exact reg.add (reg.image _ st (a.keep j)).neg a.rt
  have cm : c⁻¹∈ι.range := by
    rw [show c=2*κ from rfl,mul_inv]
    exact ι.range.mul_mem a2 km
  let p := ρ j*b*c⁻¹
  refine ⟨p,(track a.law).ratios.mul_mem sm ((track a.law).ratio_inv
    ((track a.law).fixed_ratio (x:=c) dc)),?_,?_⟩
  · have defp : p*c=ρ j*b := by unfold p;rw [mul_assoc,inv_mul_cancel₀ nc,mul_one]
    have e := congrArg D defp
    rw [prodD a.law p c,prodD a.law (ρ j) b,dc,mul_zero,add_zero] at e
    have dr := congrArg D sq
    rw [prodD a.law,prodD a.law,dx,dy] at dr
    apply mul_right_cancel₀ nc
    rw [←sq,sub_mul,mul_assoc _ (D p),mul_assoc _ p,defp,e]
    unfold c
    linear_combination ρ j*b*dr+2*db
  · exact (((Regular.of_mem rn).mul sr).mul
      (Regular.of_mem cm)).diff a.law a.dt a.closed

end Action
end
end Three.ZPlane
