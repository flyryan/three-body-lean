import ParameterRules

/-! Extending arbitrary planar variations through the distance
cover and one transcendental parameter. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E]
  {S : Subring K} {P : Body K} {φ : K[X] →+* E}

def axes (P : Body K) (φ : K[X] →+* E) : Fin 5 → E :=
  ![φ (C P.x),φ (C P.d),φ (C P.r)-φ X*φ (C P.x),φ (C P.y)+φ X*φ (C P.d),φ X]

lemma Model.kill [CharZero K] (M : P.Model S) (w : Parameter φ) {F : E → E} (f : Law F)
    (sub : ∀ x∈S, F (φ (C x))=0) (axes : ∀ i, F (P.axes φ i)=0) : ∀ x, F x=0 := by
  have z : F (φ X)=0 := axes 4
  have x : F (φ (C P.x))=0 := axes 0
  have d : F (φ (C P.d))=0 := axes 1
  have r : F (φ (C P.r))=0 := by
    have t : F (φ (C P.r)-φ X*φ (C P.x))=0 := axes 2
    rwa [f.sub,prodD f,z,x,zero_mul,mul_zero,add_zero,sub_zero] at t
  have y : F (φ (C P.y))=0 := by
    have s : F (φ (C P.y)+φ X*φ (C P.d))=0 := axes 3
    rwa [f.add,prodD f,z,d,zero_mul,mul_zero,add_zero,add_zero] at s
  have l : Rule (φ.comp C) (F ∘ (φ.comp C)) := f.pre (φ.comp C)
  have e : Rule (φ.comp C) (fun _ => (0:E)) := by constructor <;> intros <;> simp
  have a := M.ext l e sub x r y d
  exact w.generate f.field z (fun t => congrFun a t)

variable [CharZero E] (M : P.Model S) (w : Parameter φ)
include M w

lemma Model.vary (x r y d : K) :
    ∃ F, Law F ∧ (∀ a∈S, F (φ (C a))=0) ∧ F (φ (C P.x))=φ (C x) ∧
      F (φ (C P.r))=φ (C r) ∧ F (φ (C P.y))=φ (C y) ∧
      F (φ (C P.d))=φ (C d) ∧ F (φ X)=0 := by
  obtain ⟨D,l,b,e,f,g,k⟩ := M.free x r y d
  obtain ⟨F,u,z,t⟩ := w.lift l
  exact ⟨F,u,fun a m => by rw [t,b _ m,map_zero,map_zero],by rw [t,e],
    by rw [t,f],by rw [t,g],by rw [t,k],z⟩

lemma Model.choose_axes (x r y d z : E) :
    ∃ F, Law F ∧ (∀ a∈S, F (φ (C a))=0) ∧ F (φ (C P.x))=x ∧
      F (φ (C P.r))=r ∧ F (φ (C P.y))=y ∧ F (φ (C P.d))=d ∧ F (φ X)=z := by
  obtain ⟨A,da,ba,ax,ar,ay,ad,az⟩ := M.vary w 1 0 0 0
  obtain ⟨B,db,bb,bx,br,by',bd,bz⟩ := M.vary w 0 1 0 0
  obtain ⟨L,dl,bl,lx,lr,ly,ld,lz⟩ := M.vary w 0 0 1 0
  obtain ⟨V,dv,bv,vx,vr,vy,vd,vz⟩ := M.vary w 0 0 0 1
  obtain ⟨Z,dz,zz,zv⟩ := w.variable_deriv
  refine ⟨_,((((da.scale x).plus (db.scale r)).plus (dl.scale y)).plus
    (dv.scale d)).plus (dz.scale z),?_,?_,?_,?_,?_,?_⟩
  · intro a u;simp [ba a u,bb a u,bl a u,bv a u,zv]
  · simp [ax,bx,lx,vx,zv]
  · simp [ar,br,lr,vr,zv]
  · simp [ay,by',ly,vy,zv]
  · simp [ad,bd,ld,vd,zv]
  · simp [az,bz,lz,vz,zz]

lemma Model.vary_axes (a : Fin 5 → E) :
    ∃ F, Law F ∧ (∀ x∈S, F (φ (C x))=0) ∧ ∀ j, F (P.axes φ j)=a j := by
  obtain ⟨F,f,b,x,r,y,d,z⟩ := M.choose_axes w (a 0) (a 2+a 4*φ (C P.x)+φ X*a 0)
    (a 3-a 4*φ (C P.d)-φ X*a 1) (a 1) (a 4)
  refine ⟨F,f,b,?_⟩
  intro j
  fin_cases j
  · exact x
  · exact d
  · change F (φ (C P.r)-φ X*φ (C P.x))=a 2
    rw [f.sub,prodD f,r,z,x];ring
  · change F (φ (C P.y)+φ X*φ (C P.d))=a 3
    rw [f.add,prodD f,y,z,d];ring
  · exact z

theorem Model.chart [CharZero K] : ∃ q : Coordinates E, P.PlanarChart S φ q := by
  choose p l b c using fun i : Fin 5 =>
    M.vary_axes w (fun j => if i=j then 1 else 0)
  have commute (i j) (r : E) : p i (p j r)=p j (p i r) := by
    have h := law_bracket (l i) (l j)
    apply sub_eq_zero.mp
    apply M.kill w h _ _ r
    · intro a m
      simp only [bracket,b i a m,b j a m,(l i).zero,(l j).zero,sub_zero]
    · intro k
      simp only [bracket,c]
      split <;> split <;> simp [(l i).zero,(l j).zero,(l i).one,(l j).one]
  let q : Coordinates E := ⟨P.axes φ,p,l,c,commute⟩
  refine ⟨q,w,M,fun x t i => b i x t,rfl,?_,?_,rfl,rfl⟩
  · exact (sub_add_cancel _ _).symm
  · exact (add_sub_cancel_right _ _).symm

end
end Three.ZPlane.Body
