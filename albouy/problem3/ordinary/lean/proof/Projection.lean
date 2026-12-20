import Filter

/-! Isolating a single forcing term and taking the unramified
part. Successive sums across a quadratic tower avoid any hypothesis
on the signs of the unknown polynomial. -/
namespace Three
noncomputable section
open MvPolynomial SquareClasses
variable {R K : Type*} [Field R] [Field K] {P : Cover K} {D : Poly K → Poly K}

lemma Fixes.pos' {σ : K →+* K} (s : Fixes P σ) (i) :
    MvPolynomial.map σ (P.pos i)=P.pos i := by
  cases i with
  | inl j => exact (map_C σ (P.x j)).trans (congrArg C (congrFun s.pos j))
  | inr j => exact (map_C σ (P.y j)).trans (congrArg C (congrFun s.other j))

lemma Fixes.diff [CharZero K] {σ : K →+* K} (s : Fixes P σ)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0) (p : Poly K) :
    MvPolynomial.map σ (D p)=D (MvPolynomial.map σ p) := by
  let f : Poly K →+* Poly K := MvPolynomial.map σ
  have a : Rule f (f ∘ D) := d.rule.post f
  have b : Rule f (D ∘ f) := d.rule.pre f
  have eq : (f ∘ D)=(D ∘ f) := by
    apply Rule.coordinates (P:=P) a b
    · intro t ht
      simp only [Function.comp_apply,f,map_C,s.base t ht,dc t ht,map_zero]
    · intro i
      simp only [Function.comp_apply,f,s.pos' i,d.pos,map_X]
    · intro i
      simp only [Function.comp_apply,f,map_X,d.vel,map_zero]
  exact congrFun eq p

lemma drop_sum {B : Subring K} {r : K} {h : r*r∈B} {σ : K →+* K}
    (s : ∀ t∈B, σ t=t) (sr : σ r= -r) {p : Poly K}
    (c : ∀ j, p.coeff j∈root B r h) :
    ∀ j, (p+MvPolynomial.map σ p).coeff j∈B := by
  intro j
  rw [show (p+MvPolynomial.map σ p).coeff j=p.coeff j + σ (p.coeff j) by simp [coeff_map]]
  obtain ⟨a,ha,b,hb,he⟩ := c j
  rw [he,map_add,map_mul,s a ha,s b hb,sr]
  convert B.add_mem ha ha using 1
  ring

def Pulse {A : Type*} [CommRing A] (D : A → A) (q α W p : A) := q * D p - α*p = W

lemma Pulse.pair [CharZero K] {σ : K →+* K} (s : Fixes P σ)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    {q α W p} (rq : Rigid P q) (ra : Rigid P α) (rw' : Rigid P W)
    (e : Pulse D q α W p) : Pulse D q α (W+W) (p+MvPolynomial.map σ p) := by
  unfold Pulse at *
  have u := congrArg (MvPolynomial.map σ) e
  rw [map_sub,map_mul,map_mul,rq σ s,ra σ s,rw' σ s,s.diff d dc] at u
  rw [d.rule.add]
  linear_combination e+u

lemma Rigid.twice {p : Poly K} (hp : Rigid P p) : Rigid P (p+p) :=
  fun σ s => (map_add _ _ _).trans (congrArg₂ (·+·) (hp σ s) (hp σ s))

lemma base_inverse (H : Chart R K P) {x} (h : x∈P.base) : x⁻¹∈P.base := by
  rw [←H.base] at h ⊢
  obtain ⟨r,rfl⟩ := h
  exact ⟨r⁻¹,map_inv₀ _ _⟩

theorem Chart.project [CharZero K] (H : Chart R K P)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    {q α W p} (rq : Rigid P q) (ra : Rigid P α) (rw' : Rigid P W)
    (e : Pulse D q α W p) :
    ∃ t∈scaled H.L, Pulse D q α W t := by
  have s := H.independent d dc
  obtain ⟨σ,hs,bs,sa,_,_⟩ := sign_change H.holds s (x:= -P.a) (y:=P.b) (z:=P.c)
    (by ring) rfl rfl
  obtain ⟨τ,ht,bt,ta,tb,_⟩ := sign_change H.holds s (x:= P.a) (y:= -P.b) (z:=P.c)
    rfl (by ring) rfl
  obtain ⟨ρ,hr,br,ra',rb,rc⟩ := sign_change H.holds s (x:= P.a) (y:=P.b) (z:= -P.c)
    rfl rfl (by ring)
  have m (j) := H.holds.all s (p.coeff j)
  unfold tower at m
  have m₂ := drop_sum (fix_root (fix_root br ra') rb) rc m
  have m₁ := drop_sum (fix_root bt ta) tb m₂
  have m₀ := drop_sum bs sa m₁
  have e₂ := e.pair hr d dc rq ra rw'
  have e₁ := e₂.pair ht d dc rq ra rw'.twice
  have e₀ := e₁.pair hs d dc rq ra rw'.twice.twice
  have he := coefficients_in (L:=scaled H.L)
    (fun i => into_scaled H.L (H.vel i)) (fun j => m₀ j)
  have c : (8:K)⁻¹ ∈ P.base := base_inverse H (by rw [←H.base];exact ⟨8,map_ofNat _ _⟩)
  refine ⟨_,(scaled H.L).mul_mem (into_scaled H.L (H.constant c)) he,?_⟩
  have inv : C ((8:K)⁻¹)*8=(1:Poly K) := by
    rw [←map_ofNat (C : K →+* Poly K) 8,←map_mul,inv_mul_cancel₀ (by norm_num : (8:K)≠0),map_one]
  unfold Pulse at *
  rw [prodD d.rule,dc _ c,zero_mul,zero_add]
  linear_combination C ((8:K)⁻¹)*e₀+W*inv

#print axioms Chart.project
end
end Three
