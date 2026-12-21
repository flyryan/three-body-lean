module

public import LineMarks.Data8

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

def low6 (p : Params K) := -7*p.a/96+p.d/20
def low7 (p : Params K) := p.b/240-11*p.p/400+p.e/160
def low8 (p : Params K) :=
  (-p.k/800+1/525)*p.b +
  (-31*p.k^2/33600 +437*p.k/201600+457*p.n/100800-167/201600)*p.a +
  (p.k^2/4200-37*p.k/33600-11*p.n/1575+23/8400)*p.d +
  (313*p.k/50400-23/2520)*p.p - p.l/300 + (-11*p.k/11200+1/350)*p.e
def high8 (p : Params K) := 53*p.a/960-11*p.d/280

lemma six (i : I) (h : Data p d) :
    (atZero d 6).coeff 0 = low6 p := by
  have t := face i h (j:=6) (by decide) (a:=low6 p) (b:=0) (c:=0) (e:=0)
  suffices u : ∀ z : K, reading p 6 z = gain K 6 * (low6 p + 0*z + 0*z^2 + 0*z^3) by
    simpa using t u 0
  intro z
  unfold low6
  have f : factor 6 = 88473600 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,
    pivot_value _ _ _ p60,
    pivot_value _ _ _ p61,
    pivot_value _ _ _ p62,
    pivot_value _ _ _ p63,
    pivot_value _ _ _ p64,
    pivot_value _ _ _ p65,gain,f]
  ring1

lemma seven (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0) :
    (atZero d 7).coeff 0 = low7 p := by
  have t := face i h (j:=7) (by decide) (a:=low7 p) (b:=0) (c:=0) (e:=0)
  suffices u : ∀ z : K, reading p 7 z = gain K 7 * (low7 p + 0*z + 0*z^2 + 0*z^3) by
    simpa using t u 0
  intro z
  unfold low7
  have f : factor 7 = 14863564800 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,ha,hd0,
    pivot_value _ _ _ p70,
    pivot_value _ _ _ p72,
    pivot_value _ _ _ p74,
    pivot_value _ _ _ p75,gain,f]
  ring1

lemma eight (i : I) (h : Data p d) :
    (atZero d 8).coeff 0 = low8 p ∧ (atZero d 8).coeff 1 = high8 p := by
  have t := face i h (j:=8) (by decide) (a:=low8 p) (b:=high8 p) (c:=0) (e:=0)
  suffices u : ∀ z : K, reading p 8 z = gain K 8 * (low8 p + high8 p*z + 0*z^2 + 0*z^3) by
    constructor
    · simpa using t u 0
    · simpa using t u 1
  intro z
  unfold low8 high8
  have f : factor 8 = 3329438515200 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,
    pivot_value _ _ _ p80,
    pivot_value _ _ _ p81,
    pivot_value _ _ _ p82,
    checkedEntry _ _ _ data8_3,
    checkedEntry _ _ _ data8_4,
    pivot_value _ _ _ p85,gain,f]
  ring1

end

end LineMarks
