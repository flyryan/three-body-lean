module

public import Tern.Return

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

variable [Fintype ι] [DecidableEq ι] {G:ℝ}
    (hG:0<G) (hm:∀ l,0<m l)
    (op:IsOpen I) (conn:IsPreconnected I) (apart:∀t∈I,Four.Apart (q t))
    (dq:∀t∈I, HasDerivAt q (v t) t)
    (dv:∀t∈I,∀l,HasDerivAt (fun s=>v s l)
      (∑ r ∈ Finset.univ.erase l, ((G*m r) / (√((q t r-q t l) ⬝ᵥ (q t r-q t l)))^3)
        • (q t r - q t l)) t)
    (late:∀ᶠ t in atTop,t∈I)
    (limit:Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (oi:o≠i) (same:u i=u o)
    (all:∀ l,l=o ∨ l=i ∨ l=j ∨ l=k)
    (tri:(u j-u o) ⨯₃ (u k-u o)≠0)
    (planar:∀ᶠ t in atTop,∃ n:V ℝ,n≠0 ∧ ∀ l r,(q t l-q t r) ⬝ᵥ n=0)
include hG hm op conn apart dq dv late limit oi same all tri planar

/-- Four bodies with a double limiting velocity and two single limiting
velocities forming a triangle. Late coplanarity without a fixed plane
forces the same mass-preserving symmetry at every time. The two
singletons are exchanged. Reflection also exchanges the pair, while
a half-turn fixes each member of the pair. -/
theorem moving_plane (changing:¬Four.Plane I q):
    m j=m k ∧ ∃ (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool),
      Function.Involutive π ∧ (∀ l,m (π l)=m l) ∧ π j=k ∧ π k=j ∧
      (π o=if b then i else o) ∧ (π i=if b then o else i) ∧ Z ⬝ᵥ Z=1 ∧
      ∀t∈I, Linked π Z b (q t) ∧ Linked π Z b (v t):=by
  have g:Quad u o i j k:=⟨oi,same,all,tri⟩
  have a:∀ᶠ t in atTop,Harbor.flat (q t):=by
    filter_upwards [planar] with t h
    obtain ⟨n,r,z⟩:=h
    exact ⟨n,r,fun l w=>by rw [dotProduct_comm,z]⟩
  have p:Skiff.Study (fun l=>G*m l) I q v u :=
    ⟨⟨Four.newton hG hm op conn apart dq dv,late,limit⟩,g.small,⟨o,j,k,tri⟩,a,changing⟩
  obtain ⟨Z,b,π,h,d,c⟩:=solution g p
  have keep (l:ι):m (π l)=m l:=mul_left_cancel₀ hG.ne' (d.weights l)
  have r:=keep k
  rw [d.right] at r
  exact ⟨r,π,Z,b,d.reverse,keep,d.left,d.right,d.start,d.finish,h,c⟩

/-- The same nontrivial relabelling preserves all relative distances
and speeds on the full interval. -/
theorem relative_data (changing:¬Four.Plane I q):
    ∃ π:Equiv.Perm ι,π j=k ∧ π j≠j ∧ Function.Involutive π ∧ (∀ l,m (π l)=m l) ∧
      ∀t∈I,∀ l r,len (q t (π l)-q t (π r))=len (q t l-q t r) ∧
        len (v t (π l)-v t (π r))=len (v t l-v t r):=by
  obtain ⟨_,π,Z,b,e,h,w,_,_,_,_,L⟩:=
    moving_plane hG hm op conn apart dq dv late limit oi same all tri planar changing
  have s:Quad u o i j k:=⟨oi,same,all,tri⟩
  refine ⟨π,w,?_,e,h,?_⟩
  · rw [w];exact s.sep.symm
  intro t ht l r
  constructor
  · rw [(L t ht).1 l r,move_length]
  rw [(L t ht).2 l r,move_length]

end Tern
