import NullPole
import Coordinates

/-! Endgame in the rational parameter on the velocity cone. The only
field derivatives needed explicitly here are the free derivative and the
transverse change of the first coordinate. -/
namespace Three.ZPlane
noncomputable section
variable {R E : Type*} [CommRing R] [Field E] {ι : R →+* E}
  {D δ : E → E}

namespace Top

structure Side (j : Top E) (D δ : E → E) (ι : R →+* E) (a b : E) : Prop where
  da : D a=0
  db : D b=0
  nla : j.l a b≠0
  nma : j.m a b≠0
  nx : j.x a b≠0
  ny : j.y a b≠0
  safe : Transverse ι δ (j.disk a b)
  dca : δ a=0
  dcb : δ b=0
  response : ∀ d : Law D, ∃ p∈(track d).ratios,
    2*(j.x a b*j.y a b)*D p-(j.u a b*j.y a b+j.v a b*j.x a b)*p=2*j.force a b ∧
    Regular ι j.t (D p)

variable {a b e f : E} {j : Top E}
lemma Side.read (h : j.Side D δ ι a b) (k : j.Free D) (nt : j.t≠0) (ns : j.s≠0) :
    j.Visible D δ ι a b := by
  have l0 : D (j.l a b)=0 := by
    simp only [l,prodD k.law,k.law.add,h.da,h.db,k.dz,zero_mul,mul_zero,zero_add]
  have m0 : D (j.m a b)=0 := by
    simp only [m,prodD k.law,k.law.sub,h.da,h.db,k.dz,zero_mul,mul_zero,zero_add,sub_zero]
  obtain ⟨p,np,r⟩ := h.safe.lift
  obtain ⟨i,pr,pv,-⟩ := r.2
  have ac : j.disk a b≠0 := pv ▸ (map_ne_zero_iff ι h.safe.inj).mpr pr.ne_zero
  have h1 : Line D (j.x a b) (j.u a b) (j.y a b) (j.v a b) := by
    refine ⟨k.law,?_,?_,?_,?_,h.nx,h.ny,mul_ne_zero h.nla nt,mul_ne_zero h.nma ns,ac⟩
    · simp only [x,u,k.law.add,prodD k.law,l0,h.db,k.dc,k.dt];ring
    · simp only [y,v,k.law.add,prodD k.law,m0,h.da,k.dd,k.ds];ring
    · simp only [u,prodD k.law,l0,k.dt];ring
    · simp only [v,prodD k.law,m0,k.ds];ring
  obtain ⟨q,t,z,s⟩ := h.response k.law
  exact ⟨⟨k,h.da,h.db,h1,q,t,z⟩,⟨q,t,z,s⟩,h.safe,h.dca,h.dcb⟩

theorem obstruction [CharZero E] [IsDomain R] [WfDvdMonoid R] [Algebra ℚ R]
    (k : j.Free D) (nt : j.t≠0) (ns : j.s≠0) (det : a*f-b*e≠0) (nz : 1+j.z^2≠0)
    (x : j.Side D δ ι a b) (y : j.Side D δ ι e f)
    (z : j.Side D δ ι (a+e) (b+f)) (ht : j.t∈ι.range) (hs : Regular ι j.t j.gs)
    (mixed : j.gc=0 → j.frame δ) : j.n*j.g=0 := by
  have i := x.read k nt ns
  have p := y.read k nt ns
  have q := z.read k nt ns
  have h : j.Triple D a b e f := ⟨det,nz,i.pair,p.pair,q.pair⟩
  have w := flat h
  have u := mixed w.gc
  exact finish h w (i.zero w u ht hs) (p.zero w u ht hs) (q.zero w u ht hs)

end Top
end
end Three.ZPlane
