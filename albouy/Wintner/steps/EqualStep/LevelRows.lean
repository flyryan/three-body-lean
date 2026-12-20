module

public import EqualStep.Level6
public import EqualStep.Level7
public import EqualStep.Level8
public import EqualStep.Level9
public import EqualStep.Level10

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Level
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

open Check6 in
lemma stage6 (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    eval t r j6v00=0 := by
  let V:=[a,r,t,w]
  have i : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V y r := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have c : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have b : Sound panel V z w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=k.read e q i j c b (quad_ok i j (c.power 2) b j6v00 [] [] [] [] [])
    (l:=-343) (m:=10) (n:=4) (h:=2) (by decide) (by decide) valid
  have l : eval t r []=0 :=rfl
  simpa only [form,l,mul_zero,add_zero] using u

open Check7 in
lemma stage7 (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    eval t r j7v00+a^2*eval t r j7v10=0 := by
  let V:=[a,r,t,w]
  have i : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V y r := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have c : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have b : Sound panel V z w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=k.read e q i j c b (quad_ok i j (c.power 2) b j7v00 j7v10 [] [] [] [])
    (l:=-343) (m:=7200) (n:=5) (h:=1) (by decide) (by decide) valid
  have l : eval t r []=0 :=rfl
  simpa only [form,l,mul_zero,add_zero] using u

open Check8 in
lemma stage8 (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    eval t r j8v00+(a^2*eval t r j8v10+w*eval t r j8v01)=0 := by
  let V:=[a,r,t,w]
  have i : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V y r := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have c : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have b : Sound panel V z w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=k.read e q i j c b (quad_ok i j (c.power 2) b j8v00 j8v10 j8v01 [] [] [])
    (l:=49) (m:=172800) (n:=6) (h:=2) (by decide) (by decide) valid
  have l : eval t r []=0 :=rfl
  simpa only [form,l,mul_zero,add_zero] using u

open Check9 in
lemma stage9 (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    form t r (a^2) w j9v00 j9v10 j9v01 j9v20 j9v11 []=0 := by
  let V:=[a,r,t,w]
  have i : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V y r := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have c : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have b : Sound panel V z w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=k.read e q i j c b (quad_ok i j (c.power 2) b j9v00 j9v10 j9v01 j9v20 j9v11 [])
    (l:=49) (m:=74649600) (n:=7) (h:=1) (by decide) (by decide) valid
  exact u

open Check10 in
lemma stage10 (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    form t r (a^2) w j10v00 j10v10 j10v01 j10v20 j10v11 j10v02=0 := by
  let V:=[a,r,t,w]
  have i : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V y r := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have c : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have b : Sound panel V z w := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=k.read e q i j c b (quad_ok i j (c.power 2) b j10v00 j10v10 j10v01 j10v20 j10v11 j10v02)
    (l:=-7) (m:=2687385600) (n:=8) (h:=2) (by decide) (by decide) valid
  exact u

end Level

end EqualStep.Pack
