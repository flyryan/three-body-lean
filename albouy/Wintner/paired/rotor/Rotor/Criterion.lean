import Rotor.Law

noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

variable [Fintype ι] [DecidableEq ι] {G T : ℝ}

theorem from_positions (e : Fin 4 ≃ ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (apart : ∀t∈I,Four.Apart (q t))
    (dq : ∀t∈I, HasDerivAt q (v t) t)
    (dv : ∀t∈I,∀l,HasDerivAt (fun s=>v s l)
      (∑ r ∈ Finset.univ.erase l, ((G*m r) / (√((q t r-q t l) ⬝ᵥ (q t r-q t l)))^3)
        • (q t r - q t l)) t)
    (late : ∀ᶠ t in atTop,t∈I)
    (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r))
    (k : r (e 1)=r (e 0)) (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0)
    (plane : ∀ᶠ t in atTop,∃ h:V ℝ,h≠0 ∧ ∀ l j,(q t l-q t j) ⬝ᵥ h=0)
    (z : ¬Four.Plane I q) :
    ∃! b : Bool, ∃ a w d f n J, Motion m e b I q v r a w d f n J := by
  obtain ⟨_,s,b,U,i⟩:=diagnose e hG hm op conn apart dq dv late l k u plane z
  obtain ⟨a,w,d,f,n,g⟩:=frame_exists e b k u s
  have p : Four.Physical (fun i=>G*m i) I q v :=
    ⟨fun i=>mul_pos hG (hm i),op,conn,apart,dq,fun t h=>hasDerivAt_pi.mpr fun j=>by
      rw [Four.acceleration_formula]
      exact dv _ h j⟩
  obtain ⟨J,m',_⟩:=track g hm p z late l U
  refine ⟨b,⟨a,w,d,f,n,J,m'⟩,?_⟩
  rintro b' ⟨_,_,_,_,_,_,c⟩
  exact i _ c.symmetry

/-- Fix all four velocities at infinity and the full angular momentum.
The angular momentum has to lie anywhere except zero on the specified line. -/
theorem criterion (e : Fin 4 ≃ ι) (b : Bool) (hG : 0<G) (hm : ∀ i,0<m i)
    (r : Four.Row ι ℝ) (k : r (e 1)=r (e 0))
    (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0) (X : V ℝ) :
    (∃ T q v, Future (fun i=>G*m i) T q v r ∧ Mode m e b (Ioi T) q v ∧
      ∀ t > T, angular m (q t) (v t) = X) ↔
    m (e 2)=m (e 3) ∧ len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)) ∧
      (b=true → m (e 0)=m (e 1)) ∧ X≠0 ∧ axisVector e b r ⨯₃ X=0 := by
  constructor
  · rintro ⟨T,q,v,H,i,z⟩
    obtain ⟨l,y⟩:=required e hG hm r k u H
    obtain ⟨a,w,d,f,n,g⟩:=frame_exists e b k u y
    obtain ⟨J,j,_⟩:=track g hm H.physical H.changes (eventually_gt_atTop _) H.linear i
    obtain ⟨t,h⟩:=exists_gt T
    refine ⟨l,y,i.matched,by rw [←z t h];exact j.spin_ne hm h,?_⟩
    rw [axisVector,g.bisectors.1,←z t h,j.spin t h,map_smul crossProduct,LinearMap.smul_apply,
      map_smul,cross_self,smul_zero,smul_zero]
  · rintro ⟨l,y,C,h,p⟩
    obtain ⟨a,w,d,f,n,g⟩:=frame_exists e b k u y
    obtain ⟨J,j,i⟩:=g.select hm p h
    obtain ⟨T,q,v,F,U⟩:=prescribe g hG hm l C j
    exact ⟨T,q,v,F,U.symmetry,fun t z=>(U.spin t z).trans i⟩

/-- The prescribed angular vector determines which symmetry can occur. -/
theorem unambiguous (e : Fin 4 ≃ ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (r : Four.Row ι ℝ) (k : r (e 1)=r (e 0))
    (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0) (X : V ℝ)
    {b' : Bool}
    (p : ∃ T q v, Future (fun i=>G*m i) T q v r ∧ Mode m e b (Ioi T) q v ∧
      ∀ t > T, angular m (q t) (v t) = X)
    (p' : ∃ T q v, Future (fun i=>G*m i) T q v r ∧ Mode m e b' (Ioi T) q v ∧
      ∀ t > T, angular m (q t) (v t) = X) : b=b' := by
  obtain ⟨_,l,_,z,h⟩:=(criterion e b hG hm r k u X).mp p
  obtain ⟨_,_,_,_,j⟩:=(criterion e b' hG hm r k u X).mp p'
  obtain ⟨a,w,d,f,n,g⟩:=frame_exists e b k u l
  exact g.only_one z h j

end Rotor
