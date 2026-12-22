import PlaneDrift

/-! Descent of field derivatives to a subring that contains the
coefficient field. -/
namespace Three.ZPlane
noncomputable section
open SquareClasses
variable {K E : Type*} [Field K] [Field E] {φ : K →+* E} {D : K → E}

def bounded (d : Rule φ D) (L : Subring E) (s : ∀ x, φ x∈L) : Subring K where
  carrier := {x | D x∈L}
  zero_mem' := by change D 0∈L; rw [d.zero]; exact L.zero_mem
  one_mem' := by change D 1∈L; rw [d.one]; exact L.zero_mem
  add_mem' := by
    intro x y a b
    change D (x+y)∈L
    rw [d.add];exact L.add_mem a b
  neg_mem' := by
    intro x a
    change D (-x)∈L
    rw [d.neg];exact L.neg_mem a
  mul_mem' := by
    intro x y a b
    change D (x*y)∈L
    rw [d.mul]
    exact L.add_mem (L.mul_mem a (s y)) (L.mul_mem (s x) b)

lemma bounded.field (d : Rule φ D) (L : Subring E) (s : ∀ x, φ x∈L) :
    FieldInside (bounded d L s) := by
  intro x a n
  refine ⟨x⁻¹,?_,mul_inv_cancel₀ n⟩
  have b : φ x*D x⁻¹= -(D x*φ x⁻¹) := by
    rw [eq_neg_iff_add_eq_zero,add_comm,←d.mul,mul_inv_cancel₀ n,d.one]
  change D x⁻¹∈L
  have v := L.mul_mem (s x⁻¹) (L.neg_mem (L.mul_mem (show D x∈L from a) (s x⁻¹)))
  rwa [←b,←mul_assoc,←map_mul,inv_mul_cancel₀ n,map_one,one_mul] at v

lemma bounded.root [CharZero K] (d : Rule φ D) (L : Subring E) (s : ∀ x, φ x∈L)
    {r} (h : r*r∈bounded d L s) (n : r≠0) : r∈bounded d L s := by
  have eq : D (r*r)=φ (2*r)*D r := by rw [d.mul,map_mul,map_ofNat];ring
  have v := L.mul_mem (s (2*r)⁻¹) (show D (r*r)∈L from h)
  rw [eq,←mul_assoc,←map_mul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) n),map_one,
    one_mul] at v
  exact v

lemma Body.Model.restrict [CharZero K] {P : Body K} {B : Subring K}
    (M : P.Model B) (d : Rule φ D) (L : Subring E) (s : ∀ x, φ x∈L)
    (sub : ∀ x∈B, D x∈L) (hx : D P.x∈L) (hr : D P.r∈L)
    (hy : D P.y∈L) (hd : D P.d∈L) : ∀ x, D x∈L := by
  let T := bounded d L s
  have inc : P.Inside B T := ⟨fun _ h => sub _ h,hx,hr,hy,hd,bounded.field d L s⟩
  apply M.generate T inc
  intro i
  apply bounded.root _ _ _ _ (M.good.nr i)
  have a := inc.sub (M.a i)
  have b := inc.sub (M.b i)
  rw [←Body.q,M.sq]
  exact T.mul_mem (T.add_mem (T.mul_mem a inc.x) (T.mul_mem b inc.r))
    (T.add_mem (T.mul_mem a inc.y) (T.mul_mem b inc.d))

lemma pull_law {R : Type*} [CommRing R] {ψ : R →+* E} {F : E → E}
    (i : Function.Injective ψ) (f : Law F) (e : ∀ x∈ψ.range, F x∈ψ.range) :
    ∃ A, Law A ∧ ∀ x, ψ (A x)=F (ψ x) := by
  have m (x : R) : ∃ y, ψ y=F (ψ x) := e (ψ x) ⟨x,rfl⟩
  choose A h using m
  refine ⟨A,?_,h⟩
  constructor <;> intro x y <;> apply i
  · rw [h,map_add,f.add,map_add,h,h]
  · simp only [RingHom.id_apply,h,map_mul,map_add,prodD f]

lemma Body.Model.unique [CharZero K] {T : Type*} [CommRing T]
    {φ : K →+* T} {D : K → T} {P : Body K} {B : Subring K} {U : K → T}
    (M : P.Model B) (d : Rule φ D) (e : Rule φ U)
    (sub : ∀ x∈B, D x=U x) (hx : D P.x=U P.x) (hr : D P.r=U P.r)
    (hy : D P.y=U P.y) (hd : D P.d=U P.d) : D=U := by
  let w := d.minus e
  have i : P.Inside B w.ker := ⟨fun _ h => sub_eq_zero.mpr (sub _ h),
    sub_eq_zero.mpr hx,sub_eq_zero.mpr hr,sub_eq_zero.mpr hy,sub_eq_zero.mpr hd,w.field⟩
  have m (j) : P.ρ j∈w.ker := by
    have a := i.sub (M.a j)
    have b := i.sub (M.b j)
    apply w.root _ (mul_ne_zero (M.good.nr j) (M.good.nr j))
    rw [←Body.q,M.sq]
    exact w.ker.mul_mem (w.ker.add_mem (w.ker.mul_mem a i.x) (w.ker.mul_mem b i.r))
      (w.ker.add_mem (w.ker.mul_mem a i.y) (w.ker.mul_mem b i.d))
  exact funext fun x => sub_eq_zero.mp (M.generate _ i m x)

lemma Body.Model.ext [CharZero K] {P : Body K} {B : Subring K} {U : K → E}
    (M : P.Model B) (d : Rule φ D) (e : Rule φ U)
    (sub : ∀ x∈B, D x=U x) (hx : D P.x=U P.x) (hr : D P.r=U P.r)
    (hy : D P.y=U P.y) (hd : D P.d=U P.d) : D=U := by
  exact M.unique d e sub hx hr hy hd
end
end Three.ZPlane
