import Normal

/-! If the three squared distances have independent square classes,
the common fixed field of the distance signs is exactly the base field.
Everything is constructed using the product-ring field lemma. -/
namespace Three
noncomputable section
open SquareClasses
variable {K : Type*} [Field K]

def fstSet (T : Subring (K × K)) : Subring K where
  carrier := {x | ∃ y : K, (x,y) ∈ T}
  zero_mem' := ⟨0,T.zero_mem⟩
  one_mem' := ⟨1,T.one_mem⟩
  neg_mem' := by rintro _ ⟨y,hy⟩; exact ⟨-y,T.neg_mem hy⟩
  add_mem' := by rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩; exact ⟨y+z,T.add_mem hy hz⟩
  mul_mem' := by rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩; exact ⟨y*z,T.mul_mem hy hz⟩

lemma field_fstSet {T : Subring (K × K)} (t : FieldInside T) :
    FieldInside (fstSet T) := by
  rintro a ⟨b,hb⟩ na
  obtain ⟨c,hc,h⟩ := t _ hb (fun e => na (congrArg Prod.fst e))
  exact ⟨c.1,⟨c.2,hc⟩,congrArg Prod.fst h⟩

lemma sign_lift {T : Subring (K × K)} (t : FieldInside T)
    (all : ∀ x, x ∈ fstSet T) :
    ∃ σ : K →+* K, ∀ x y, (x,y) ∈ T → σ x=y := by
  have exists' (a : K) : ∃ b, (a,b) ∈ T := all a
  choose f hf using exists'
  have uniq (a b : K) (h : (a,b) ∈ T) : f a=b :=
    sub_eq_zero.mp (zero_snd t (show (a-a,f a-b) ∈ T from T.sub_mem (hf a) h) (sub_self _))
  let σ : K →+* K :=
    { toFun := f
      map_zero' := uniq 0 0 T.zero_mem
      map_one' := uniq 1 1 T.one_mem
      map_add' := fun a b => uniq _ _ (T.add_mem (hf a) (hf b))
      map_mul' := fun a b => uniq _ _ (T.mul_mem (hf a) (hf b)) }
  exact ⟨σ,uniq⟩

structure Holds (P : Cover K) (B : Subring K) : Prop where
  field : FieldInside B
  sub : P.base ≤ B
  hx (i) : P.x i ∈ B
  hy (i) : P.y i ∈ B

abbrev Independent (P : Cover K) (B : Subring K) :=
  Seven B (P.a*P.a) (P.b*P.b) (P.c*P.c)

lemma Holds.all {P : Cover K} {B : Subring K} (h : Holds P B)
    [CharZero K] (s : Independent P B) : ∀ a, a ∈ tower s :=
  P.generated _ (h.sub.trans (tower_in s)) (fun i => tower_in s (h.hx i))
    (fun i => tower_in s (h.hy i)) (tower_x s) (tower_y s) (tower_z s)
    (tower_field s h.field)

theorem sign_change [CharZero K] {P : Cover K} {B : Subring K}
    (h : Holds P B) (s : Independent P B) {x y z : K}
    (a : x*x=P.a*P.a) (b : y*y=P.b*P.b) (c : z*z=P.c*P.c) :
    ∃ σ : K →+* K, Fixes P σ ∧ (∀ t ∈ B, σ t=t) ∧ σ P.a=x ∧ σ P.b=y ∧ σ P.c=z := by
  obtain ⟨T,t,sub,u,v,w⟩ := sign_pairs h.field s
    (rfl : P.a*P.a=P.a*P.a) (rfl : P.b*P.b=P.b*P.b) (rfl : P.c*P.c=P.c*P.c) a b c
  have incl : B ≤ fstSet T := fun y hy => ⟨y,sub ⟨hy,rfl⟩⟩
  have all := P.generated (fstSet T) (h.sub.trans incl) (fun i => incl (h.hx i))
    (fun i => incl (h.hy i)) ⟨_,u⟩ ⟨_,v⟩ ⟨_,w⟩ (field_fstSet t)
  obtain ⟨σ,eq⟩ := sign_lift t all
  have id (m) (hm : m∈B) := eq m m (sub ⟨hm,rfl⟩)
  exact ⟨σ,⟨fun m hm => id m (h.sub hm),funext fun i => id _ (h.hx i),
    funext fun i => id _ (h.hy i)⟩,id,eq _ _ u,eq _ _ v,eq _ _ w⟩

lemma fix_root {B : Subring K} {x : K} {hx : x*x ∈ B} {σ : K →+* K}
    (s : ∀ a ∈ B, σ a=a) (sx : σ x=x) :
    ∀ a ∈ root B x hx, σ a=a := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  rw [map_add,map_mul,sx,s a ha,s b hb]

lemma drop_root [CharZero K] {B : Subring K} {x : K} {hx : x*x ∈ B}
    {a : K} (ha : a ∈ root B x hx) {σ : K →+* K}
    (s : ∀ u ∈ B, σ u=u) (sx : σ x = -x) (sa : σ a=a) : a∈B := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ha
  rw [map_add,map_mul,sx,s u hu,s v hv] at sa
  have e : v*x=0 := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination -sa
  rwa [e,add_zero]

theorem fixed_field [CharZero K] {P : Cover K} {B : Subring K}
    (h : Holds P B) (s : Independent P B) {a : K}
    (e : ∀ σ : K →+* K, Fixes P σ → σ a=a) : a∈B := by
  obtain ⟨σ,hs,bs,sa,sb,sc⟩ := sign_change h s (x:= -P.a) (y:=P.b) (z:=P.c)
    (by ring) rfl rfl
  obtain ⟨τ,ht,bt,ta,tb,tc⟩ := sign_change h s (x:= P.a) (y:= -P.b) (z:=P.c)
    rfl (by ring) rfl
  obtain ⟨ρ,hr,br,ra,rb,rc⟩ := sign_change h s (x:= P.a) (y:=P.b) (z:= -P.c)
    rfl rfl (by ring)
  have m := h.all s a
  unfold tower at m
  have m₂ := drop_root m (fix_root (fix_root br ra) rb) rc (e ρ hr)
  have m₁ := drop_root m₂ (fix_root bt ta) tb (e τ ht)
  exact drop_root m₁ bs sa (e σ hs)

#print axioms fixed_field
end
end Three
