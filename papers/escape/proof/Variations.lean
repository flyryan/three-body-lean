import Edges
/-! Position and velocity variations in directions determined by a
single edge. Everything is defined on the actual polynomial ring. -/
namespace Three
noncomputable section
open MvPolynomial
section operators
variable {A : Type*} [CommRing A] {S T : A → A}

lemma br_vec (S T : A → A) (x : V A) :
    bracket S T ∘ x = S ∘ (T ∘ x)-T ∘ (S ∘ x) := rfl
lemma op_sub (S T : A → A) (x : V A) :
    (fun p => S p-T p) ∘ x=S ∘ x-T ∘ x := rfl
lemma op_add (S T : A → A) (x : V A) :
    (fun p => S p+T p) ∘ x=S ∘ x+T ∘ x := rfl
lemma op_scale (a : A) (S : A → A) (x : V A) :
    (fun p => a*S p) ∘ x=a • (S ∘ x) := rfl
lemma dif_const_smul (s : Law S) {a : A} (z : S a=0) (x : V A) :
    S ∘ (a • x)=a • (S ∘ x) := by rw [dif_smul s,z,zero_smul,zero_add]

end operators
namespace System
variable {R K : Type*} [Field R] [Field K] {M : System R K}
    {Y Z : Poly K → Poly K}

structure Der (M : System R K) (Y : Poly K → Poly K) : Prop where
  law : Law Y
  dc : ∀ t∈M.P.base, Y (C t)=0

lemma Der.add (y : M.Der Y) (z : M.Der Z) : M.Der (fun p => Y p+Z p) :=
  ⟨y.law.plus z.law,fun a ha => by simp only [y.dc a ha,z.dc a ha,zero_add]⟩
lemma Der.sub (y : M.Der Y) (z : M.Der Z) : M.Der (fun p => Y p-Z p) :=
  ⟨y.law.minus z.law,fun a ha => by simp only [y.dc a ha,z.dc a ha,sub_zero]⟩
lemma Der.mul (y : M.Der Y) (a) : M.Der (fun p => a*Y p) :=
  ⟨y.law.scale a,fun t h => by simp only [y.dc t h,mul_zero]⟩
lemma Der.br (y : M.Der Y) (z : M.Der Z) : M.Der (bracket Y Z) :=
  ⟨law_bracket y.law z.law,fun t h => by
    simp only [bracket,y.dc t h,z.dc t h,y.law.zero,z.law.zero,sub_zero]⟩
lemma Der.B0 (y : M.Der Y) (e r) : Y (M.B e r)=0 := y.dc _ (M.ec e r)
lemma Der.ext [CharZero K] (y : M.Der Y) (z : M.Der Z)
    (q : ∀ e, Y ∘ M.q e=Z ∘ M.q e) (v : ∀ e, Y ∘ M.vel e=Z ∘ M.vel e) :
    Y=Z := by
  apply y.law.coordinates (P:=M.P) z.law (fun t h => (y.dc t h).trans (z.dc t h).symm)
  · rintro (j|j)
    · exact congrFun (q .x) j
    · exact congrFun (q .y) j
  · rintro (j|j)
    · exact congrFun (v .x) j
    · exact congrFun (v .y) j

lemma Der.along [CharZero K] (y : M.Der Y) :
    Y=Three.along M.D (Y ∘ M.P.pos) (Y ∘ X) := by
  apply y.law.coordinates (P:=M.P) (along_law M.law _ _)
  · intro t h;rw [y.dc t h,along_base M.law _ _ (M.dc _ h)]
  · intro i;rw [along_q M.free];rfl
  · intro i;rw [along_v M.dX];rfl

lemma Der.scalar [CharZero K] (y : M.Der Y) {t} (h : M.D (C t)=0) :
    Y (C t)=0 := (congrFun y.along _).trans (along_base M.law _ _ h)

variable (M)
lemma streamDer : M.Der M.D := ⟨M.law,M.dc⟩
def col (e : Edge) (a : V (Poly K)) : Idx → Poly K :=
  pack ((C (M.lcol e):Poly K) • a) ((C (M.rcol e):Poly K) • a)
def Q (e : Edge) (a : V (Poly K)) := along M.D (M.col e a) 0
def Vd (e : Edge) (a : V (Poly K)) := derivVec (M.col e a)
def shear (e : Edge) := M.Q e (M.vel e)
lemma position (e a) : M.Der (M.Q e a) :=
  ⟨along_law M.law _ _,fun t h => along_base M.law _ _ (M.dc t h)⟩
lemma velocityDer (e a) : M.Der (M.Vd e a) :=
  ⟨deriv_law _,fun _ _ => derivVec_C _ _⟩
lemma shearDer (e) : M.Der (M.shear e) := M.position _ _

lemma Qq (e a r) : M.Q e a ∘ M.q r=M.B e r • a := by
  have x : M.Q e a ∘ M.q .x=M.B e .x • a :=
    funext fun i => along_q M.free (M.col e a) 0 (Sum.inl i)
  have y : M.Q e a ∘ M.q .y=M.B e .y • a :=
    funext fun i => along_q M.free (M.col e a) 0 (Sum.inr i)
  cases r
  · exact x
  · exact y
  · rw [M.qz,dif_add (M.position e a).law,x,y]
    simp only [B,entry,map_add,add_smul]

lemma Qv (e a r) : M.Q e a ∘ M.vel r=0 := by
  have x : M.Q e a ∘ M.vel .x=0 := funext fun i => along_v M.dX (M.col e a) 0 (Sum.inl i)
  have y : M.Q e a ∘ M.vel .y=0 := funext fun i => along_v M.dX (M.col e a) 0 (Sum.inr i)
  cases r
  · exact x
  · exact y
  · rw [M.vz,dif_add (M.position e a).law,x,y,add_zero]

lemma Vq (e a r) : M.Vd e a ∘ M.q r=0 := by
  funext i
  exact derivVec_C (M.col e a) (M.edge r i)
lemma Vv (e a r) : M.Vd e a ∘ M.vel r=M.B e r • a := by
  have x : M.Vd e a ∘ M.vel .x=M.B e .x • a :=
    funext fun i => derivVec_X (M.col e a) (Sum.inl i)
  have y : M.Vd e a ∘ M.vel .y=M.B e .y • a :=
    funext fun i => derivVec_X (M.col e a) (Sum.inr i)
  cases r
  · exact x
  · exact y
  · rw [M.vz,dif_add (M.velocityDer e a).law,x,y]
    simp only [B,entry,map_add,add_smul]

lemma Sq (r e) : M.shear r ∘ M.q e=M.B r e • M.vel r := M.Qq _ _ _
lemma Sv (r e) : M.shear r ∘ M.vel e=0 := M.Qv _ _ _

#print axioms Der.scalar
end System
end
end Three
