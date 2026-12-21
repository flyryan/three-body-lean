module

public import LineSign.Exact
public import LineSign.Entries

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def u : Scheme := raw .left
def v : Scheme := raw .right
def L := (1+u)^4
def R := (u+v)^4
def K := (1+u+v)^4

def ca := L*(R-v^4)*(K+u^4) - u^4*(L+R)*(K-v^4)
def cb := L*(R-v^4)*(K-1) - R*(L-1)*(K-v^4)
def cc := u^4*(L+R)*(K-1) - R*(L-1)*(K+u^4)

theorem aEntry : validate 32 Entry.wa ca 1=true := by decide +kernel
theorem cEntry : validate 32 Entry.wc cc 1=true := by decide +kernel
def a := exactForm 32 Entry.wa ca 1 aEntry
def c := exactForm 32 Entry.wc cc 1 cEntry
def dTop := a+u^4*cb
theorem dEntry : validate 38 Entry.wd dTop L=true := by decide +kernel
def d := exactForm 38 Entry.wd dTop L dEntry
def f := a+c-cb

def p0 := (1+u)*d-a-u*cb
def q0 := f-a-(u+v)*(cb-d)
theorem pEntry : validate 38 Entry.point p0 1=true := by decide +kernel
theorem qEntry : validate 38 Entry.tip q0 1=true := by decide +kernel
def p := exactForm 38 Entry.point p0 1 pEntry
def q := exactForm 38 Entry.tip q0 1 qEntry

def gap := u*v*(1+u)*(u+v)*(1+u+v)
def height := u*v*(1+u)*(u+v)
def lift := height * gap^2
def step := height * u * v

structure Row where
  first : Scheme
  next : Scheme
  third : Scheme
  last : Scheme

def weights : Row := ⟨(u+v)*p-u*q,(1+u)*q-(1+u+v)*p,-q,p⟩
def products : Row := ⟨0,weights.next*a,weights.third*dTop,weights.last*K*f⟩

def e01 (n : ℕ) := gap^2 * (0:Scheme)^n
def e02 (n : ℕ) :=
  let g:=u*v*(u+v)*(1+u+v)
  g^2*(g*p)^n
def e03 (n : ℕ) := height^2*(height*q)^n
def e12 (n : ℕ) :=
  let g:=v*(1+u)*(u+v)*(1+u+v)
  g^2*(g*p)^n
def e13 (n : ℕ) :=
  let g:=u*v*(1+u)*(1+u+v)
  g^2*(g*q)^n
def e23 (n : ℕ) :=
  let g:=u*(1+u)*(u+v)*(1+u+v)
  g^2*(g*(q-p))^n

def force (m : Row) (n : ℕ) : Row := ⟨
  m.next*e01 n + m.third*e02 n + m.last*e03 n,
  m.third*e12 n + m.last*e13 n - m.first*e01 n,
  m.last*e23 n - m.first*e02 n - m.next*e12 n,
  -(m.first*e03 n + m.next*e13 n + m.third*e23 n)⟩

def diff (r : Row) := u*r.first-(1+u)*r.next+r.third

def pair (r : Row) :=
  weights.first*r.first+weights.next*r.next+weights.third*r.third+weights.last*r.last

end Pencil

end LineSign
