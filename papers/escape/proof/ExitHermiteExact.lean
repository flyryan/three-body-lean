import ExitQuarticFinal

/-! Rational exactness on the product of the two signed square roots. -/
namespace Three.ExitHermite
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


def radius (a s : E) := s^2+a^2
def size (a b h s : E) := radius a s * radius b (s+h)
def drift (a b h s : E) := s * radius b (s+h) + (s+h)*radius a s

def integrates (j : FieldOf K →+* E) (D : E → E) (s A B H P : E) :=
  ∃ u ∈ j.fieldRange, size A B H s *D u-drift A B H s*u=P

variable {A B H : E}
omit [CharZero K] in
lemma integrates.add (l : Law D) (p : integrates j D s A B H X) (r : integrates j D s A B H Y) :
    integrates j D s A B H (X+Y) := by
  obtain ⟨x,xr,rfl⟩:=p
  obtain ⟨y,yr,rfl⟩:=r
  exact ⟨x+y,j.fieldRange.add_mem xr yr,by rw [l.add];ring⟩

omit [CharZero K] in
lemma integrates.sub (l : Law D) (p : integrates j D s A B H X) (r : integrates j D s A B H Y) :
    integrates j D s A B H (X-Y) := by
  obtain ⟨x,xr,rfl⟩:=p
  obtain ⟨y,yr,rfl⟩:=r
  exact ⟨x-y,j.fieldRange.sub_mem xr yr,by rw [l.sub];ring⟩

omit [CharZero K] in
lemma integrates.scale (l : Law D) (d : D Y=0) (y : Y∈j.fieldRange)
    (p : integrates j D s A B H X) : integrates j D s A B H (Y*X) := by
  obtain ⟨x,xr,rfl⟩:=p
  exact ⟨Y*x,j.fieldRange.mul_mem y xr,by rw [prodD l,d];ring⟩

omit [CharZero K] in
lemma integrates.negate (p : integrates j D s (-A) B H X) :
    integrates j D s A B H X := by simpa only [integrates,size,drift,radius,neg_sq] using p

end
end Three.ExitHermite
