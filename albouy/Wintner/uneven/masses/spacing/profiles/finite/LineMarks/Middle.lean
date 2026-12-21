module

public import LineMarks.Data9
public import LineMarks.Early

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

def low9 (p : Params K) :=
  (403*p.k^2/2419200-1021*p.k/3386880+391*p.n/5644800-937/8467200)*p.b +
  (-3377*p.k^2/4233600+11611*p.k/16934400+11677*p.n/8467200+1819/2419200)*p.p +
  (6397*p.k/5644800-2449/5644800)*p.l +
  (67*p.k^2/627200-107*p.k/376320-563*p.n/806400-127/940800)*p.e
def high9 (p : Params K) := -121*p.b/26880+673*p.p/23520-3*p.e/448

lemma ninth (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0) :
    (atZero d 9).coeff 0 = low9 p ∧ (atZero d 9).coeff 1 = high9 p := by
  have t := face i h (j:=9) (by decide) (a:=low9 p) (b:=high9 p) (c:=0) (e:=0)
  suffices u : ∀ z : K, reading p 9 z = gain K 9 * (low9 p + high9 p*z + 0*z^2 + 0*z^3) by
    constructor
    · simpa using t u 0
    · simpa using t u 1
  intro z
  unfold low9 high9
  have f : factor 9 = 958878292377600 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,ha,hd0,
    checkedEntry _ _ _ data9_0,
    checkedEntry _ _ _ data9_2,
    checkedEntry _ _ _ data9_4,
    checkedEntry _ _ _ data9_5,gain,f]
  ring1

end

end LineMarks
