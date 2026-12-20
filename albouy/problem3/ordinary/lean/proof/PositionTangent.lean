import ReverseFrame

/-! Position tangents for a divisor modulo a quadratic in velocities.
The kinetic equation is constant in every position direction. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K E : Type} [Field R] [Field K] [Field E]
    {T p : Poly K} {ψ : Poly K →+* E}

def PairKernel (ψ : Poly K →+* E) (T p : Poly K) :=
  ∀ q, ψ q=0 ↔ cut T p ∣ cut T q

lemma PairKernel.left (k : PairKernel ψ T p) : ψ T=0 :=
  (k T).mpr (by rw [cut_self];exact dvd_zero _)

lemma PairKernel.right (k : PairKernel ψ T p) : ψ p=0 := (k p).mpr (dvd_refl _)

lemma PairKernel.kill {Y : Poly K → E} (k : PairKernel ψ T p) (d : Rule ψ Y)
    (t : Y T=0) (s : Y p=0) : ∀ q, ψ q=0 → Y q=0 := by
  intro q h
  obtain ⟨r,a,e⟩ := cut_dvd.mp ((k q).mp h)
  have w := congrArg Y e
  rw [d.sub,d.mul,d.mul,t,s,k.left,k.right,zero_mul,zero_mul,zero_mul,zero_mul,
    add_zero,sub_zero] at w
  simpa using w

namespace System
variable (M : System R K) (φ : Poly K →+* E)

def positionStep (i : Idx) :=
  along M.D (fun j => if i=j then 1 else 0) 0

lemma position_rule (i) : M.Der (M.positionStep i) :=
  ⟨along_law M.law _ _,fun _ t => along_base M.law _ _ (M.dc _ t)⟩

lemma position_q (i j) : M.positionStep i (M.P.pos j)=if i=j then 1 else 0 :=
  along_q (P:=M.P) M.free _ _ _

lemma position_v (i j) : M.positionStep i (X j)=0 := along_v M.dX _ _ _

lemma position_t [CharZero K] (i) : M.positionStep i M.kin=0 := by
  have x : M.positionStep i ∘ M.vel .x=0 :=
    funext fun j => M.position_v i (Sum.inl j)
  have y : M.positionStep i ∘ M.vel .y=0 :=
    funext fun j => M.position_v i (Sum.inr j)
  rw [M.dkin (M.position_rule i),x,y,zero_dot,zero_dot,zero_add]

def px (q : Poly K) : V E := fun i => φ (M.positionStep (.inl i) q)
def py (q : Poly K) : V E := fun i => φ (M.positionStep (.inr i) q)

def tangentQ (a b : V E) (q : Poly K) :=
  M.px φ q ⋆₃ a + M.py φ q ⋆₃ b

lemma tangent_rule (a b : V E) : Rule φ (M.tangentQ φ a b) := by
  have l (i) : Law (M.positionStep i) := (M.position_rule i).law
  constructor
  · intro f g
    simp only [tangentQ,px,py,dot3,(l _).add,map_add];ring
  · intro f g
    simp only [tangentQ,px,py,dot3,prodD (l _),map_add,map_mul];ring

lemma tang_x (a b : V E) (i : Fin 3) : M.tangentQ φ a b (C (M.P.x i))=a i := by
  change M.tangentQ φ a b (M.P.pos (.inl i))=a i
  fin_cases i <;> simp [tangentQ,px,py,dot3,M.position_q]

lemma tang_y (a b : V E) (i : Fin 3) : M.tangentQ φ a b (C (M.P.y i))=b i := by
  change M.tangentQ φ a b (M.P.pos (.inr i))=b i
  fin_cases i <;> simp [tangentQ,px,py,dot3,M.position_q]

lemma tang_v (a b : V E) (i : Idx) : M.tangentQ φ a b (X i)=0 := by
  simp [tangentQ,px,py,dot3,M.position_v]

lemma tang_t [CharZero K] (a b : V E) : M.tangentQ φ a b M.kin=0 := by
  simp [tangentQ,px,py,dot3,M.position_t]

variable {M} [CharZero K]

theorem position_plane (k : PairKernel ψ M.kin p) :
    Plane (ψ ∘ left K) (ψ ∘ right K) ((ψ.comp C) ∘ M.P.x) ((ψ.comp C) ∘ M.P.y)
      (M.px ψ p) (M.py ψ p) := by
  intro a b h
  have l := M.tangent_rule ψ a b
  let J := descend l (k.kill l (M.tang_t ..) h)
  exact ⟨J,fun i => ⟨left K i,rfl,M.tang_v ..⟩,fun i => ⟨right K i,rfl,M.tang_v ..⟩,
    fun i => ⟨C (M.P.x i),rfl,M.tang_x ..⟩,fun i => ⟨C (M.P.y i),rfl,M.tang_y ..⟩⟩

def coneJet (k : PairKernel ψ M.kin p) (t : cut M.kin p ∣ cut M.kin (M.D p)) : Jet E :=
  descend (φ:=ψ) (D:=ψ ∘ M.D) (M.free.rule.post ψ)
    (k.kill (M.free.rule.post ψ) (by simp [M.stream_kin]) ((k _).mpr t))

theorem cone_frame (k : PairKernel ψ M.kin p) (t : cut M.kin p ∣ cut M.kin (M.D p)) :
    PositionFrame (coneJet k t) ((ψ.comp C) ∘ M.P.x) ((ψ.comp C) ∘ M.P.y)
      (ψ ∘ left K) (ψ ∘ right K) := by
  refine ⟨?_,fun i => ⟨C (M.P.x i),rfl,congrArg ψ (M.free.posX i)⟩,
    fun i => ⟨C (M.P.y i),rfl,congrArg ψ (M.free.posY i)⟩,
    fun i => ⟨left K i,rfl,by simp [left,M.free.vel]⟩,
    fun i => ⟨right K i,rfl,by simp [right,M.free.vel]⟩,
    _,_,position_plane k⟩
  rw [←map_cross]
  obtain ⟨i,hi⟩ := exists_coord M.P.xy
  intro e
  exact hi ((ψ.comp C).injective ((congrFun e i).trans (map_zero (ψ.comp C)).symm))

#print axioms cone_frame
end System
end
end Three
