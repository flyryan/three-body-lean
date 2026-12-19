module

public import Tilt.Components

/-! Each unordered pair contributes once to the tidal coefficients. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [Roots F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {e f n A B : V F} {m l o k X Y : F}

def lengths (q : Q F) (Y : F) (i j : Idx) := len (q i - q j)/Y

def loop (g : Idx → Idx → F) := g 0 1 + g 1 2 + g 2 0

def System.work (M : System) (q : Q F) (x y : V F) (i j : Idx) :=
  -(M.mass i * M.mass j * M.interaction q i j) * ((x i-x j)*(y i-y j))

theorem System.transfer (M : System) (q : Q F) (A e : V F) :
    M.ip A (comp (M.accel q) e) = loop (M.work q A (comp q e)) := by
  let z (i j : Idx) := M.mass i * A i *
    (((M.mass j * M.interaction q i j) • (q j - q i)) ⬝ᵥ e)
  have c (i j) : z i j + z j i = M.work q A (comp q e) i j := by
    unfold z work comp
    rw [M.pair_coeff q i j,smul_dotProduct,smul_dotProduct,sub_dotProduct,sub_dotProduct,
      smul_eq_mul,smul_eq_mul]
    ring
  rw [loop,← c,← c,← c,← pairs z (by intro i; simp [z])]
  simp only [System.ip_eq,Fin.sum_univ_three,z,comp,System.accel,add_dotProduct,mul_add]

variable [IsStrictOrderedRing F]

theorem System.normalized (M : System) (q : Q F) (A B e : V F)
    (X Y : F) (h : comp q e = X • A) (y : 0 < Y) (Z : V F) :
    M.ip Z (comp (M.accel q) e) =
      X/Y^3 * loop (fun i j => (M.bond A B (lengths q Y) i j).weight *
        ((Z i-Z j)*(A i-A j))) := by
  have eq (i j) : M.work q Z (X • A) i j =
      X/Y^3 * ((M.bond A B (lengths q Y) i j).weight *((Z i-Z j)*(A i-A j))) := by
    simp only [System.work,System.interaction,System.bond,Edge.weight,System.mass,System.grav,
      lengths,Pi.smul_apply,smul_eq_mul,map_mul,div_pow,div_div_eq_mul_div]
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    field_simp
  rw [M.transfer,h,loop,loop,eq,eq,eq]
  ring

omit [Algebra ℝ F] in
theorem shape_dist (fr : Ortho e f n) (hq : comp q n = 0) (yy : 0 < Y)
    (hx : comp q e = X • A) (hy : comp q f = Y • B) (i j) :
    lengths q Y i j ^ 2 = (X/Y)^2*(A i-A j)^2 + (B i-B j)^2 := by
  have h (a) : q a = (X*A a) • e + (Y*B a) • f := by
    rw [fr.recover hq,hx,hy]; rfl
  have s : q i-q j = (X*(A i-A j)) • e + (Y*(B i-B j)) • f := by
    rw [h,h,mul_sub,mul_sub,sub_smul,sub_smul]; abel
  rw [lengths,div_pow,len_sq,s]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    fr.en,fr.fn,fr.ef,fr.fe]
  field_simp
  ring

theorem pull_aa (M : System) (h : comp q e = X • A) (B : V F) (yp : 0 < Y) :
    M.ip A (comp (M.accel q) e) =
      X/Y^3 * loop (fun i j => (M.bond A B (lengths q Y) i j).a) := by
  simpa only [Edge.a,System.bond,sq] using M.normalized q A B e X Y h yp A

theorem pull_ab (M : System) (h : comp q f = Y • B) (A : V F) (yp : 0 < Y) :
    M.ip A (comp (M.accel q) f) =
      Y/Y^3 * loop (fun i j => (M.bond A B (lengths q Y) i j).c) := by
  simpa only [Edge.c,System.bond,Edge.weight] using M.normalized q B A f Y Y h yp A

theorem pull_bb (M : System) (h : comp q f = Y • B) (A : V F) (yp : 0 < Y) :
    M.ip B (comp (M.accel q) f) =
      Y/Y^3 * loop (fun i j => (M.bond A B (lengths q Y) i j).b) := by
  simpa only [Edge.b,System.bond,Edge.weight,sq] using M.normalized q B A f Y Y h yp B

end Tilt
