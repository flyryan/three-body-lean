module

public import Axis.Edges

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


def Linear (D : Derivation ℤ F F) (x y z : F) :=
  ∃ a∈still D, ∃ b∈still D, z=a*x+b*y
namespace Linear
variable {u v x y t : F}

theorem left : Linear D x y x := ⟨1,(still D).one_mem,0,(still D).zero_mem,by ring⟩
theorem right : Linear D x y y := ⟨0,(still D).zero_mem,1,(still D).one_mem,by ring⟩

theorem sub (l : Linear D u v x) (r : Linear D u v y) :
    Linear D u v (x-y) := by
  obtain ⟨a,i,b,j,e⟩ := l
  obtain ⟨c,p,d,q,f⟩ := r
  exact ⟨_,(still D).sub_mem i p,_,(still D).sub_mem j q,by rw [e,f];ring⟩

theorem div (l : Linear D u v x) (r : y∈still D) :
    Linear D u v (x/y) := by
  obtain ⟨a,i,b,j,e⟩ := l
  exact ⟨_,(still D).div_mem i r,_,(still D).div_mem j r,by rw [e];ring⟩

theorem wronskian (a b c d : F) (i : a∈still D) (j : b∈still D)
    (k : c∈still D) (l : d∈still D)
    (h : x=a*u+b*v) (e : y=c*u+d*v) :
    x*D y-y*D x=(a*d-b*c)*(u*D v-v*D u) := by
  rw [h,e,map_add,map_add,D.leibniz,D.leibniz,D.leibniz,D.leibniz]
  rw [show D a=0 from i,show D b=0 from j,show D c=0 from k,show D d=0 from l]
  simp only [smul_eq_mul];ring

theorem change (r : Linear D u v x) (s : Linear D u v y)
    (h : x*D y≠y*D x) (t' : Linear D u v t) : Linear D x y t := by
  obtain ⟨a,i,b,j,e⟩ := r
  obtain ⟨c,k,d,l,f⟩ := s
  obtain ⟨g,p,w,q,n⟩ := t'
  have m := wronskian a b c d i j k l e f
  have nz : a*d-b*c ≠ 0 := by intro bad;rw [bad,zero_mul] at m;exact h (sub_eq_zero.mp m)
  let B := still D
  have det := B.sub_mem (B.mul_mem i l) (B.mul_mem j k)
  refine ⟨_,B.div_mem (B.sub_mem (B.mul_mem p l) (B.mul_mem q k)) det,
    _,B.div_mem (B.sub_mem (B.mul_mem i q) (B.mul_mem j p)) det,?_⟩
  rw [e,f,n,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff nz];ring
end Linear
end Axis
