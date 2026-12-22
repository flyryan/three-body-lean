import IsoOrderFinal

/-! The changing slope gives a Riccati variable. Its transverse equation linearizes without dividing by 1+c. -/
namespace Three.IsoBinet
noncomputable section
open IsoOrder
variable {E : Type*} [Field E] {D : E → E} {v z b R t κ c L w A q : E}


def osc (D : E → E) (v z : E) := D z+v*z
def vertical (D : E → E) (v z c : E) := v*osc D v z-(1+c)*z

theorem constant (d : Law D) (u : D (D v)= -2*D v*v) : D (D v+v^2)=0 := by
  rw [d.add,u,sq,prodD d]
  ring

lemma pair (d : Law D) (k : D c=0) (j : D v=c-v^2)
    (p : D (D z)= -(1+2*D v)*z) :
    D (osc D v z)=vertical D v z c ∧
    D (vertical D v z c)= -osc D v z := by
  have a : D (osc D v z)=vertical D v z c:=by
    rw [vertical,osc,d.add,prodD d,p,j]
    ring
  refine ⟨a,?_⟩
  rw [vertical,d.sub,prodD d,prodD d,d.add,d.one,k,j,a]
  unfold vertical osc
  ring

lemma inverse (d : Law D) (j : D v=c-v^2) (h : D v≠0) :
    D v⁻¹=1-c*(v⁻¹)^2 ∧ D v⁻¹≠0 := by
  have a : v≠0:=fun e=>h (e.symm ▸ d.zero)
  have b:=LineResidue.inv d a
  refine ⟨?_,?_⟩
  · rw [b,j]
    field_simp
    ring
  rw [b]
  exact mul_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ (inv_ne_zero a))

lemma tilted (d : Law D) (j : D v=c-v^2) (h : D v≠0) (z : E) :
    D (v⁻¹*z)=v⁻¹*(osc D v z-c*(v⁻¹*z)) ∧
    v⁻¹*vertical D v z c=osc D v z-(1+c)*(v⁻¹*z) := by
  have a : v≠0:=fun e=>h (e.symm ▸ d.zero)
  rw [prodD d,(inverse d j h).1,vertical,osc]
  constructor <;> field_simp
  ring

end
end Three.IsoBinet
