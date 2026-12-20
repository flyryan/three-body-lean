module

public import EqualStep.Newton

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

noncomputable def down (b : ps) : ps :=
  PowerSeries.mk fun n => cf (n+1) b

lemma lower (h : cf 0 b=0) : px*down b=b := by
  ext n
  cases n with
  | zero => rw [h];simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul,down,PowerSeries.coeff_mk]

lemma Agrees.down (a : Agrees s X (n+1) f b) :
    Agrees s X n (tail f) (Pack.down b) := by
  intro k h
  rw [Pack.down,PowerSeries.coeff_mk]
  exact a _ (Nat.succ_le_succ h)

noncomputable def axisRow (P : Label→ps) (i : Label) := P i-P 0

noncomputable def crossRow (L N : Label→ps) (i j : Label) :=
  down (axisRow L i) * down (axisRow N j) - down (axisRow L j) * down (axisRow N i)

noncomputable def leading (P L N : Label→ps) :=
  axisRow P 1*crossRow L N 2 3 + axisRow P 2*crossRow L N 3 1 +
  axisRow P 3*crossRow L N 1 2

variable {x y z : Field}
lemma Column.chop (a : Column s X n x P) (i : Label) :
    Agrees s X n (Pack.chop x i) (axisRow P i) :=
  (a i).difference (a 0)

lemma wedge_ok (l : Column s X (n+1) y L) (o : Column s X (n+1) z N) (i j : Label) :
    Agrees s X n (wedge s y z i j) (crossRow L N i j) :=
  ((l.chop i).down.product (o.chop j).down).difference
    ((l.chop j).down.product (o.chop i).down)

lemma crossRow_eq (l : cf 0 (axisRow L i)=0) (m : cf 0 (axisRow L j)=0)
    (u : cf 0 (axisRow N i)=0) (v : cf 0 (axisRow N j)=0) :
    px*(px*crossRow L N i j) = axisRow L i*axisRow N j - axisRow L j*axisRow N i := by
  unfold crossRow
  linear_combination
    px*down (axisRow N j)*lower l + axisRow L i*lower v -
    px*down (axisRow N i)*lower m - axisRow L j*lower u

lemma ident (h : Script r a β δ t p w J P L N) :
    px*(px*leading P L N)=0 := by
  have hL (i : Label) : cf 0 (axisRow L i)=0 := by
    simp only [axisRow,map_sub,h.second.start,sub_zero]
  have hN (i : Label) : cf 0 (axisRow N i)=0 := by
    simp only [axisRow,map_sub,h.third.start,sub_zero]
  have A := h.flat
  simp only [Horizon.tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,Beam.cut,
    Function.id_def] at A
  change axisRow P 1*(axisRow L 2*axisRow N 3 - axisRow L 3*axisRow N 2) +
    axisRow P 2*(axisRow L 3*axisRow N 1 - axisRow L 1*axisRow N 3) +
    axisRow P 3*(axisRow L 1*axisRow N 2 - axisRow L 2*axisRow N 1)=0 at A
  rw [←crossRow_eq (hL 2) (hL 3) (hN 2) (hN 3),
    ←crossRow_eq (hL 3) (hL 1) (hN 3) (hN 1),
    ←crossRow_eq (hL 1) (hL 2) (hN 1) (hN 2)] at A
  unfold leading
  linear_combination A

theorem Given.probe (g : Given s X d r a β δ t p w) (k : Script r a β δ t p w J P L N)
    (n : ℕ) : Sound s X (vrow s d n) 0 := by
  have a:=g.run_ok k n
  have o (i j l : Label) := ((a.fst.chop i).lower (Nat.le_succ n)).product
    (wedge_ok a.snd a.thd j l)
  refine ((((o 1 2 3) n le_rfl).add ((o 2 3 1) n le_rfl)).add
    ((o 3 1 2) n le_rfl)).congr ?_
  rw [←map_add,←map_add]
  have e:=congrArg (cf (n+1+1)) (ident k)
  rwa [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul,map_zero] at e

end EqualStep.Pack
