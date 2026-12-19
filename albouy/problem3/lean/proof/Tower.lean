import Radical

/-! The sign-change argument in a product ring. The first projection of
a subfield of F × F is injective. It follows that a relation involving
three independent roots also holds after changing any of their signs. -/
namespace Three
noncomputable section
open SquareClasses

section Tower
variable {A : Type*} [CommRing A] {S : Subring A} {x y z : A}

def tower (s : Seven S (x*x) (y*y) (z*z)) : Subring A :=
  root (root (root S x s.ma) y (old_mem s.ma s.mb))
    z (old_mem (old_mem s.ma s.mb) (old_mem s.ma s.mc))

lemma root_self (h : x*x ∈ S) : x ∈ root S x h :=
  ⟨0,S.zero_mem,1,S.one_mem,by ring⟩

lemma tower_in (s : Seven S (x*x) (y*y) (z*z)) : S ≤ tower s :=
  fun _ h => old_mem _ (old_mem _ (old_mem _ h))

lemma tower_x (s : Seven S (x*x) (y*y) (z*z)) : x ∈ tower s :=
  old_mem _ (old_mem _ (root_self _))

lemma tower_y (s : Seven S (x*x) (y*y) (z*z)) : y ∈ tower s :=
  old_mem _ (root_self _)

lemma tower_z (s : Seven S (x*x) (y*y) (z*z)) : z ∈ tower s :=
  root_self _

lemma root_le {T : Subring A} {h : x*x ∈ S} (e : S ≤ T) (m : x ∈ T) :
    root S x h ≤ T := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact T.add_mem (e ha) (T.mul_mem (e hb) m)

lemma tower_le (s : Seven S (x*x) (y*y) (z*z)) {T : Subring A}
    (e : S ≤ T) (mx : x ∈ T) (my : y ∈ T) (mz : z ∈ T) :
    tower s ≤ T := root_le (root_le (root_le e mx) my) mz

lemma tower_field [CharZero A] (s : Seven S (x*x) (y*y) (z*z)) (hs : FieldInside S) :
    FieldInside (tower s) := by
  have fy : ¬Sq (root S x s.ma) (y*y) := fun q =>
    (square_descent hs s.ma s.na s.mb q).elim s.nb s.ba
  have fz : ¬Sq (root S x s.ma) (z*z) := fun q =>
    (square_descent hs s.ma s.na s.mc q).elim s.nc s.ca
  have fzy : ¬Sq (root S x s.ma) (z*z*(y*y)) := fun q =>
    (square_descent hs s.ma s.na (S.mul_mem s.mc s.mb) q).elim s.cb s.cba
  have hx := root_field hs s.ma s.na
  have gz : ¬Sq (root (root S x s.ma) y (old_mem s.ma s.mb)) (z*z) := fun q =>
    (square_descent hx (old_mem s.ma s.mb) fy (old_mem s.ma s.mc) q).elim fz fzy
  exact root_field (root_field hx (old_mem s.ma s.mb) fy)
    (old_mem (old_mem s.ma s.mb) (old_mem s.ma s.mc)) gz

end Tower

variable {F : Type*} [Field F]

def diag (B : Subring F) : Subring (F × F) where
  carrier := {p | p.1 ∈ B ∧ p.1=p.2}
  zero_mem' := ⟨B.zero_mem,rfl⟩
  one_mem' := ⟨B.one_mem,rfl⟩
  neg_mem' := by
    rintro x ⟨hx,he⟩
    exact ⟨B.neg_mem hx,congrArg Neg.neg he⟩
  add_mem' := by
    rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
    exact ⟨B.add_mem hx hy,congrArg₂ (·+·) he hf⟩
  mul_mem' := by
    rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
    exact ⟨B.mul_mem hx hy,congrArg₂ (·*·) he hf⟩

lemma field_diag {B : Subring F} (hb : FieldInside B) : FieldInside (diag B) := by
  rintro ⟨x,y⟩ ⟨hx,he⟩ hn
  change x=y at he
  subst y
  have nx : x≠0 := by intro e;apply hn;rw [e];rfl
  obtain ⟨t,ht,et⟩ := hb x hx nx
  exact ⟨(t,t),⟨ht,rfl⟩,Prod.ext et et⟩

lemma diag_seven {B : Subring F} {p q r : F × F}
    (h : Seven B p.1 q.1 r.1)
    (hp : p.1=p.2) (hq : q.1=q.2) (hr : r.1=r.2) :
    Seven (diag B) p q r := by
  have lift {s : F × F} (bad : ¬Sq B s.1) : ¬Sq (diag B) s := by
    rintro ⟨z,⟨hz,_⟩,eq⟩
    exact bad ⟨z.1,hz,congrArg Prod.fst eq⟩
  exact ⟨⟨h.ma,hp⟩,⟨h.mb,hq⟩,⟨h.mc,hr⟩,
    lift h.na,lift h.nb,lift h.nc,lift h.ba,lift h.ca,lift h.cb,lift h.cba⟩

lemma zero_snd {T : Subring (F × F)} (t : FieldInside T) {a b : F}
    (h : (a,b) ∈ T) (e : a=0) : b=0 := by
  by_contra ne
  obtain ⟨c,_,ec⟩ := t _ h (fun ee => ne (congrArg Prod.snd ee))
  have bad : a*c.1=1 := congrArg Prod.fst ec
  simp [e] at bad

lemma field_ratios (J : Jet F) : FieldInside J.ratios :=
  fun a ha na => ⟨a⁻¹,J.ratio_inv ha,mul_inv_cancel₀ na⟩

/-- A field in the product ring containing the diagonal coefficient field
and each pair of selected radical values. -/
theorem sign_pairs [CharZero F] {B : Subring F} (hb : FieldInside B)
    {a b c x y z x' y' z' : F} (s : Seven B a b c)
    (hx : x*x=a) (hy : y*y=b) (hz : z*z=c)
    (hx' : x'*x'=a) (hy' : y'*y'=b) (hz' : z'*z'=c) :
    ∃ T : Subring (F × F), FieldInside T ∧ diag B ≤ T ∧
      (x,x') ∈ T ∧ (y,y') ∈ T ∧ (z,z') ∈ T := by
  have e : Seven (diag B) ((x,x')*(x,x')) ((y,y')*(y,y')) ((z,z')*(z,z')) :=
    diag_seven (by simpa only [Prod.fst_mul,hx,hy,hz] using s)
      (hx.trans hx'.symm) (hy.trans hy'.symm) (hz.trans hz'.symm)
  exact ⟨tower e,tower_field e (field_diag hb),tower_in e,tower_x e,tower_y e,tower_z e⟩

#print axioms sign_pairs
end
end Three
