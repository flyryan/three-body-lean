import NullResponse

/-! The free and next-to-free equations already contradict one
another on the plane. The residual term can be any even expression,
so the sign of the energy is irrelevant. -/
namespace Three.ZPlane
noncomputable section
variable {R E : Type*} [CommRing R] [Field E] {ι : R →+* E}
  {D : E → E} {t k : E} {ρ : Fin 3 → E}

def tri (f : Fin 3 → E) := f 0+f 1+f 2

lemma tri_map (σ : E →+* E) (f : Fin 3 → E) :
    σ (tri f)=tri (fun i => σ (f i)) := by simp only [tri,map_add]

namespace Action
variable (A : Action ι D t ρ)
include A

lemma middle {b : Fin 3 → E} {h : E} (s : ∀ i j, A.σ i (b j)=b j)
    (e : ∀ i, A.σ i h=h)
    (a : D k=h+tri (fun i => b i/(ρ i)^3)) (i : Fin 3) :
    D k-A.σ i (D k)=2*b i/(ρ i)^3 := by
  rw [a,map_add,e,tri_map]
  simp only [map_div₀,map_pow,A.reverse,s,tri]
  fin_cases i <;> norm_num <;> ring

lemma preserve {x} (h : D x=0) (i) : A.σ i x=x :=
  A.fix i x ((track A.law).fixed_ratio (x:=x) h)
lemma along {x y} (h : D x=y) (g : D y=0) (i) : A.σ i x=x :=
  A.fix i x ((track A.law).shift_ratio (x:=x) (u:=y) h g)

lemma respect {j : Top E} {a b} (k : j.Free D) (da : D a=0) (db : D b=0) (i) :
    A.σ i (j.force a b)=j.force a b := by
  have d := A.law
  have dt := d.neg j.gc |>.trans (by rw [k.dgc,neg_zero])
  have ds := d.neg j.gd |>.trans (by rw [k.dgd,neg_zero])
  simp only [Top.force,Top.inner,Top.x,Top.y,Top.l,Top.m,map_mul,map_add,map_sub,map_ofNat,
    A.preserve da,A.preserve db,A.along k.dc k.dt,A.along k.dd k.ds,A.preserve k.dt,
    A.preserve k.ds,A.preserve k.dz,A.preserve k.dn,A.preserve k.dg,
    A.preserve k.dgd,A.preserve k.dgz,A.along k.dgt dt,A.along k.dgs ds]
end Action

structure Geometry (q : Coordinates E) (a b ρ κ : Fin 3 → E) : Prop where
  ca : ∀ i, q.constant (a i)
  cb : ∀ i, q.constant (b i)
  ck : ∀ i, q.constant (κ i)
  nk : ∀ i, κ i≠0
  nr : ∀ i, ρ i≠0
  square : ∀ i, ρ i*ρ i=(a i*q.c+b i*(q.t+q.z*q.c))*(a i*(q.s-q.z*q.d)+b i*q.d)
  sa : a 2=a 0+a 1
  sb : b 2=b 0+b 1
  det : a 0*b 1-b 0*a 1≠0

namespace Geometry
variable {q : Coordinates E} {a b κ : Fin 3 → E} (h : Geometry q a b ρ κ)
  (i : Fin 3) (n g : E)
include h
lemma square_side : ρ i*ρ i=(q.jet n g).x (a i) (b i)*(q.jet n g).y (a i) (b i) := by
  rw [h.square]
  simp only [Coordinates.jet,Top.x,Top.y,Top.l,Top.m]
  ring
lemma dx : q.stream ((q.jet n g).x (a i) (b i))=(q.jet n g).u (a i) (b i) := by
  simp only [Coordinates.jet,Top.x,Top.u,Top.l,q.law.add,prodD q.law,
    q.still (h.ca i),q.still (h.cb i)]
  norm_num [Coordinates.c,Coordinates.d,Coordinates.t,Coordinates.z,q.along]
lemma dy : q.stream ((q.jet n g).y (a i) (b i))=(q.jet n g).v (a i) (b i) := by
  simp only [Coordinates.jet,Top.y,Top.v,Top.m,q.law.add,q.law.sub,prodD q.law,
    q.still (h.ca i),q.still (h.cb i)]
  norm_num [Coordinates.s,Coordinates.d,Coordinates.z,q.along]
end Geometry
end
end Three.ZPlane
