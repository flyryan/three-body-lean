module

public import LineScale.Law
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


open LineDigits.Pack
variable (p : Params R)

def ub := p.b / 66528
def ua := p.a / 66528
def ue := p.e / 66528

def hd := p.d - 97020*ua p
def hp := p.p - (10080*ub p + (16800*p.k+29442)*ua p + 15120*ue p)
def hl := p.l - ((10416-6168*p.k)*ub p +
    (19816*p.k*p.k + 20065*p.k-112794*p.n-41580*p.w-17453)*ua p+
    (8568*p.k+15624)*ue p)

def cal : Model R :=
  ⟨p.k,p.n,p.w,![ub p,ua p,ue p,hd p,hp p,hl p]⟩


lemma cal_zero (e : (cal p).u=0) : p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0 := by
  have f : ub p=0 ∧ ua p=0 ∧ ue p=0 ∧ hd p=0 ∧ hp p=0 ∧ hl p=0 :=
    ⟨congrFun e 0,congrFun e 1,congrFun e 2,congrFun e 3,congrFun e 4,congrFun e 5⟩
  obtain ⟨b,a,g,d,s,t⟩:=f
  simp [hd,hp,hl,a,b,g] at d s t
  unfold ub at b
  unfold ua at a
  unfold ue at g
  exact ⟨(div_eq_zero_iff.mp b).resolve_right (by norm_num),
    (div_eq_zero_iff.mp a).resolve_right (by norm_num),d,s,t,
    (div_eq_zero_iff.mp g).resolve_right (by norm_num)⟩

lemma in_b : Same (cal p) true (fun i=>(six i.val).b) p.b := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,ub]


lemma in_a : Same (cal p) true (fun i=>(six i.val).a) p.a := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,ua]

lemma in_e : Same (cal p) true (fun i=>(six i.val).e) p.e := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,ue]

lemma in_d : Same (cal p) true (fun i=>(six i.val).d) p.d := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,hd]
  ring1

lemma in_p : Same (cal p) true (fun i=>(six i.val).p) p.p := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,hp]
  ring1

lemma in_l : Same (cal p) true (fun i=>(six i.val).l) p.l := by
  simp [Same,cal,Fin.sum_univ_succ,six,Pack.select,target,aux,hl]
  ring1

omit [CharZero R] in
lemma in_k : Same (cal p) false (fun _=>Pack.k) p.k := Same.const (read_k ..)
omit [CharZero R] in
lemma in_n : Same (cal p) false (fun _=>Pack.n) p.n := Same.const (read_n ..)
omit [CharZero R] in
lemma in_w : Same (cal p) false (fun _=>Pack.w) p.w := Same.const (read_w ..)

end

end LineScale
