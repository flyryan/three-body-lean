module

public import ThreeBody.SpatialWeighRank

/-! # The linear system obtained from three distances and their derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open Sides
variable {p q : Shape} {x y z u v w : Row} {d l : Trace}
  {T T' i i' j j' k k' : ℝ}

def sizeA (p : Shape) := p.a.s 0
def sizeB (p : Shape) := p.b.s 0
def sizeC (p : Shape) := p.c.s 0

lemma force_formula (T i : ℝ) (x y z : Row) :
    force T i x y z 0 =
      -T * x.s 0 * cube (x.s 0) + i * impulse (x.s 0) (y.s 0) (z.s 0) := by
  simp only [force,Sides.along,across,mid,impulse,response,factor,cube]
  ring

/-- Curvature here is the second time derivative, divided by two. -/
def curvature (s : Trace) := deriv (deriv s) 0 / 2

lemma curvature_eq (H : Sides.Law T i d x y z) :
    curvature x.s = x.v 0 + force T i x y z 0 := by
  unfold curvature
  rw [H.size.eq.deriv_eq,(H.slope.self_of_nhds.const_mul 2).deriv]
  ring

def Read (x u : Row) := x.s 0 = u.s 0 ∧ curvature x.s = curvature u.s

def Readings (p q : Shape) := Read p.a q.a ∧ Read p.b q.b ∧ Read p.c q.c

lemma measured (H : Sides.Law T i d x y z) (K : Sides.Law T' i' l u v w)
    (ha : Read x u) (hb : Read y v) (hc : Read z w)
    (hv : x.v 0 = u.v 0) :
    impulse (x.s 0) (y.s 0) (z.s 0)*(i-i') = x.s 0 * cube (x.s 0) * (T-T') := by
  have hm := ha.2
  rw [curvature_eq H,curvature_eq K,force_formula,force_formula,←ha.1,←hb.1,←hc.1,←hv] at hm
  linear_combination hm

def EqualSpeeds (p q : Shape) :=
  p.a.v 0 = q.a.v 0 ∧ p.b.v 0 = q.b.v 0 ∧ p.c.v 0 = q.c.v 0

structure System (p : Shape) (s a b c : ℝ) : Prop where
  sum : s = a+b+c
  A : impulse (sizeA p) (sizeB p) (sizeC p)*a = sizeA p*cube (sizeA p)*s
  B : impulse (sizeB p) (sizeC p) (sizeA p)*b = sizeB p*cube (sizeB p)*s
  C : impulse (sizeC p) (sizeA p) (sizeB p)*c = sizeC p*cube (sizeC p)*s

theorem equations (H : Sides.Dynamics T i j k p) (K : Sides.Dynamics T' i' j' k' q)
    (ht : T=i+j+k) (ht' : T'=i'+j'+k') (he : Readings p q) (hv : EqualSpeeds p q) :
    System p (T-T') (i-i') (j-j') (k-k') :=
  ⟨by rw [ht,ht']; ring,
    measured H.first K.first he.1 he.2.1 he.2.2 hv.1,
    measured H.second K.second he.2.1 he.2.2 he.1 hv.2.1,
    measured H.third K.third he.2.2 he.1 he.2.1 hv.2.2⟩

theorem recover (H : Sides.Dynamics T i j k p) (K : Sides.Dynamics T' i' j' k' q)
    (ht : T=i+j+k) (ht' : T'=i'+j'+k') (he : Readings p q) (hv : EqualSpeeds p q)
    (ha : 0 < area (sizeA p) (sizeB p) (sizeC p))
    (hn : ¬ (sizeA p = sizeB p ∧ sizeB p = sizeC p)) :
    i=i' ∧ j=j' ∧ k=k' := by
  have g := equations H K ht ht' he hv
  have a := g.A
  have b := g.B
  have c := g.C
  rw [g.sum] at a b c
  obtain ⟨h₁,h₂,h₃⟩ := nonsingular H.first.pos H.second.pos H.third.pos ha hn a b c
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,sub_eq_zero.mp h₃⟩

end ThreeBody.Space.Weighing
