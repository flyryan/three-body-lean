module

public import LineMarks.Data11
public import LineMarks.Data13
public import LineMarks.Middle

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

def high11 (p : Params K) := 15*p.b/3584-12499*p.p/483840+19*p.e/3072
def high13 (p : Params K) := -53497*p.b/14192640+36941*p.p/1626240-39*p.e/7040

def beneath (p : Params K) (j : ℕ) (b e c l : K) :=
  (ub p*b+ue p*e+hp p*c+hl p*l)/gain K j

set_option maxHeartbeats 1500000

lemma term11 (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0) :
    (atZero d 11).coeff 2 = high11 p := by
  let a : K := beneath p 11 (at_data11_0_0 p.k p.n)
    (at_data11_2_0 p.k p.n)
    (at_data11_4_0 p.k p.n)
    (at_data11_5_0 p.k p.n)
  let b : K := beneath p 11 (at_data11_0_1 p.k p.n)
    (at_data11_2_1 p.k p.n)
    (at_data11_4_1 p.k p.n)
    (at_data11_5_1 p.k p.n)
  let c : K := high11 p
  let e : K := 0
  suffices u : ∀ z : K, reading p 11 z = gain K 11 * (a + b*z + c*z^2 + e*z^3) by
    simpa [c] using face i h (by decide) u 2
  intro z
  unfold a b c e high11 beneath
  have f : factor 11 = 151886321512611840000 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,ha,hd0,
    checkedEntry _ _ _ data11_0,
    checkedEntry _ _ _ data11_2,
    checkedEntry _ _ _ data11_4,
    checkedEntry _ _ _ data11_5,gain,f]
  ring1


lemma term13 (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0) :
    (atZero d 13).coeff 3 = high13 p := by
  let a : K := beneath p 13 (at_data13_0_0 p.k p.n)
    (at_data13_2_0 p.k p.n)
    (at_data13_4_0 p.k p.n)
    (at_data13_5_0 p.k p.n)
  let b : K := beneath p 13 (at_data13_0_1 p.k p.n)
    (at_data13_2_1 p.k p.n)
    (at_data13_4_1 p.k p.n)
    (at_data13_5_1 p.k p.n)
  let c : K := beneath p 13 (at_data13_0_2 p.k p.n)
    (at_data13_2_2 p.k p.n)
    (at_data13_4_2 p.k p.n)
    (at_data13_5_2 p.k p.n)
  let e : K := high13 p
  suffices u : ∀ z : K, reading p 13 z = gain K 13 * (a + b*z + c*z^2 + e*z^3) by
    simpa [e] using face i h (by decide) u 3
  intro z
  unfold a b c e high13 beneath
  have f : factor 13 = 50042290121403248148480000 := by decide +kernel
  simp [reading,ub,ua,ue,hd,hp,hl,rebase,ha,hd0,
    checkedEntry _ _ _ data13_0,
    checkedEntry _ _ _ data13_2,
    checkedEntry _ _ _ data13_4,
    checkedEntry _ _ _ data13_5,gain,f]
  ring1

end

end LineMarks
