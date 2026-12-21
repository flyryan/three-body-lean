module

public import LineVary.Pair

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]
variable {I : Type} [Fintype I] {d : Table I A} {y : Flight I A}
  {r w : A} {q : Pair A K}

def push (f : A →+* K) (d : Table I A) : Table I K :=
  ⟨fun i=>f (d.t i), fun i=>f (d.s i), fun i=>f (d.ax i),
   fun i=>f (d.ay i), fun i=>f (d.az i)⟩

def move (f : A⟦X⟧ → K⟦X⟧) (y : Flight I A) : Flight I K :=
  ⟨y.u.apply f, y.m.apply f,y.z.apply f,fun i=>f (y.f i)⟩

structure Fixed (q : Pair A K) (d : Table I A) : Prop where
  t (i : I) : q.slope (d.t i)=0
  s (i : I) : q.slope (d.s i)=0
  x (i : I) : q.slope (d.ax i)=0
  y (i : I) : q.slope (d.ay i)=0
  z (i : I) : q.slope (d.az i)=0

omit [Fintype I] in
lemma up_lane (q : Pair A K) (d : Table I A) (v : Triple A⟦X⟧) (i : I) :
    q.up (lane d v i)=lane (push q.atV d) (v.apply q.up) i := by
  simp only [lane,map_add,map_mul,Pair.up_C,push,Triple.apply]

omit [Fintype I] in
lemma diff_lane (s : Fixed q d) (v : Triple A⟦X⟧) (i : I) :
    q.diff (lane d v i)=lane (push q.atV d) (v.apply q.diff) i := by
  simp only [lane,map_add,Pair.diff_mul,Pair.up_C,Pair.diff_C,s.s i,s.t i,map_zero,
    zero_mul,zero_add,push,Triple.apply]

lemma up_scan (q : Pair A K) (a : I→A) (v : I→A⟦X⟧) :
    q.up (scan a v) = scan (fun i=>q.atV (a i)) (fun i=>q.up (v i)) := by
  simp only [scan,map_sum,map_mul,Pair.up_C]

lemma diff_scan (a : I→A) (s : ∀ i,q.slope (a i)=0) (v : I→A⟦X⟧) :
    q.diff (scan a v) = scan (fun i=>q.atV (a i)) (fun i=>q.diff (v i)) := by
  simp only [scan,map_sum,Pair.diff_mul,Pair.up_C,Pair.diff_C,s,map_zero,zero_mul,zero_add]

lemma up_step (q : Pair A K) {v a : A⟦X⟧} (h : Advance v a) :
    Advance (q.up v) (q.up a) := by
  intro i hi
  simpa only [Pair.up_coeff,map_mul,map_add,map_sub,map_ofNat,map_one,map_natCast]
    using congrArg q.atV (h i hi)

lemma diff_step (q : Pair A K) {v a : A⟦X⟧} (h : Advance v a) :
    Advance (q.diff v) (q.diff a) := by
  intro i hi
  simpa only [Pair.diff_coeff,Pair.mul,map_mul q.atV,map_add,map_sub,
    map_ofNat q.atV,map_one q.atV,map_natCast q.atV,q.nat,q.one,q.two,
    zero_add,add_zero,zero_mul,mul_zero,sub_zero]
    using congrArg q.slope (h i hi)

lemma up_drive (q : Pair A K) {v : Triple A⟦X⟧} {a : I→A⟦X⟧} (h : Drive d v a) :
    Drive (push q.atV d) (v.apply q.up) (fun i=>q.up (a i)) := by
  refine ⟨?_,?_,?_⟩
  · have t:=up_step q h.x
    rw [up_scan] at t;exact t
  · have t:=up_step q h.y
    rw [up_scan] at t;exact t
  · have t:=up_step q h.z
    rw [up_scan] at t;exact t

lemma diff_drive (s : Fixed q d) {v : Triple A⟦X⟧} {a : I→A⟦X⟧} (h : Drive d v a) :
    Drive (push q.atV d) (v.apply q.diff) (fun i=>q.diff (a i)) := by
  refine ⟨?_,?_,?_⟩
  · have t:=diff_step q h.x
    rw [diff_scan _ s.x] at t; exact t
  · have t:=diff_step q h.y
    rw [diff_scan _ s.y] at t; exact t
  · have t:=diff_step q h.z
    rw [diff_scan _ s.z] at t; exact t

end

end LineVary
