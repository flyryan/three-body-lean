module

public import LineMarks.Response

@[expose] public section
namespace LineMarks
noncomputable section
open LineDigits Pack
variable {F : Type} [CommRing F]

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def data11_0_0 := (-lit 196959435698995200) +
    (-lit 3295429791087329280)*n +
    (-lit 33711346528309739520)*n*n +
    (-lit 70664262806226862080)*k +
    lit 182837058488091279360*k*n +
    lit 334673284190699520*k*k +
    lit 108031499169316208640*k*k*n +
    (-lit 25690010022712442880)*k*k*k +
    (-lit 21725881929836789760)*k*k*k*k

def at_data11_0_0 (x y : F) := read x y 0 data11_0_0

@[simp] lemma fix_data11_0_0 (x y z : F) :
    read x y z data11_0_0 = at_data11_0_0 x y := by
  simp [data11_0_0,at_data11_0_0]

def data11_0_1 := lit 1099325520054331637760 +
    (-lit 4508684076758996090880)*n +
    (-lit 404734041791995576320)*k +
    lit 879704432239297167360*k*k

def at_data11_0_1 (x y : F) := read x y 0 data11_0_1

@[simp] lemma fix_data11_0_1 (x y z : F) :
    read x y z data11_0_1 = at_data11_0_1 x y := by
  simp [data11_0_1,at_data11_0_1]

theorem data11_0 : same 11 0 (
    data11_0_0 +
    data11_0_1*w +
    (lit 2740282383956705280000)*w*w) := by decide +kernel

def data11_2_0 := (-lit 16188002123592499200) +
    (-lit 97517945545744711680)*n +
    lit 59739743142134415360*n*n +
    (-lit 38059278739911475200)*k +
    (-lit 384723935873665597440)*k*n +
    lit 72656277221670912000*k*k +
    (-lit 164109794724229939200)*k*k*n +
    lit 102206621627166228480*k*k*k +
    lit 28043119195135672320*k*k*k*k

def at_data11_2_0 (x y : F) := read x y 0 data11_2_0

@[simp] lemma fix_data11_2_0 (x y z : F) :
    read x y z data11_2_0 = at_data11_2_0 x y := by
  simp [data11_2_0,at_data11_2_0]

def data11_2_1 := lit 1096949759819309383680 +
    lit 6238493183072293355520*n +
    (-lit 1373205965625580584960)*k +
    (-lit 1215945535382901227520)*k*k

def at_data11_2_1 (x y : F) := read x y 0 data11_2_1

@[simp] lemma fix_data11_2_1 (x y z : F) :
    read x y z data11_2_1 = at_data11_2_1 x y := by
  simp [data11_2_1,at_data11_2_1]

theorem data11_2 : same 11 2 (
    data11_2_0 +
    data11_2_1*w +
    (lit 3170626961575772160000)*w*w) := by decide +kernel

def data11_4_0 := lit 4793360921395200 +
    lit 873349471272960*n +
    (-lit 3213545365831680)*n*n +
    lit 7940871290880000*k +
    lit 13416365461340160*k*n +
    (-lit 625308189327360)*k*k +
    lit 6499798572072960*k*k*n +
    (-lit 2838533190451200)*k*k*k +
    (-lit 606240547799040)*k*k*k*k

def at_data11_4_0 (x y : F) := read x y 0 data11_4_0

@[simp] lemma fix_data11_4_0 (x y z : F) :
    read x y z data11_4_0 = at_data11_4_0 x y := by
  simp [data11_4_0,at_data11_4_0]

def data11_4_1 := lit 166210073348014080 +
    (-lit 337411351007723520)*n +
    (-lit 404116812469370880)*k +
    lit 194397636604723200*k*k

def at_data11_4_1 (x y : F) := read x y 0 data11_4_1

@[simp] lemma fix_data11_4_1 (x y z : F) :
    read x y z data11_4_1 = at_data11_4_1 x y := by
  simp [data11_4_1,at_data11_4_1]

theorem data11_4 : same 11 4 (
    data11_4_0 +
    data11_4_1*w +
    ((-lit 3923667188711424000))*w*w) := by decide +kernel

def data11_5_0 := (-lit 5290979858841600) +
    (-lit 4625456053616640)*n +
    lit 68551327088640*k +
    (-lit 4200025911459840)*k*n +
    lit 9099375846359040*k*k +
    lit 3845447504363520*k*k*k

def at_data11_5_0 (x y : F) := read x y 0 data11_5_0

@[simp] lemma fix_data11_5_0 (x y z : F) :
    read x y z data11_5_0 = at_data11_5_0 x y := by
  simp [data11_5_0,at_data11_5_0]

def data11_5_1 := lit 232206253424640000 +
    (-lit 276684018706022400)*k

def at_data11_5_1 (x y : F) := read x y 0 data11_5_1

@[simp] lemma fix_data11_5_1 (x y z : F) :
    read x y z data11_5_1 = at_data11_5_1 x y := by
  simp [data11_5_1,at_data11_5_1]

theorem data11_5 : same 11 5 (
    data11_5_0 +
    data11_5_1*w) := by decide +kernel

end

end LineMarks
