import Mathlib

/-! Exact finite certificates used in the three-equal-terms argument.
The rank bound and the infinite lifting step are in the accompanying proof. -/
namespace ThreeEqual
set_option maxHeartbeats 3000000

theorem mod11 (a b : ℤ) (he : a^5+3*b^5=1) : 11 ∣ b ∧ ¬11 ∣ a := by
  have h := congrArg (fun n : ℤ => (n:ZMod 11)) he
  push_cast at h
  have t : ∀ x y : ZMod 11, x^5+3*y^5=1 → y=0 ∧ x≠0 := by decide +kernel
  obtain ⟨h1,h2⟩ := t _ _ h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h1,
    fun ha => h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr ha)⟩

theorem inverses {R : Type*} [CommRing R] (t : R) (h : t^5=3) :
    (1+t+t^3)*(t^3+t^2-t-2)=1 ∧
    (1+2*t-t^2-t^3)*(13*t^4+16*t^3+20*t^2+25*t+31)=1 := by
  constructor <;> ring_nf <;>
    simp only [show t^7=3*t^2 by rw [show (7:ℕ)=5+2 by decide,pow_add,h],
      show t^6=3*t by rw [pow_succ,h],h] <;> ring

abbrev K := ZMod 121
structure V where
  a : K
  b : K
  c : K
  d : K
  e : K
  deriving DecidableEq

def times (x y : V) : V :=
  ⟨x.a*y.a+3*(x.b*y.e+x.c*y.d+x.d*y.c+x.e*y.b),
   x.a*y.b+x.b*y.a+3*(x.c*y.e+x.d*y.d+x.e*y.c),
   x.a*y.c+x.b*y.b+x.c*y.a+3*(x.d*y.e+x.e*y.d),
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a+3*x.e*y.e,
   x.a*y.e+x.b*y.d+x.c*y.c+x.d*y.b+x.e*y.a⟩

def code : List Bool → ℕ
  | [] => 0
  | b::bs => 2*code bs + if b then 1 else 0

def power (x : V) : List Bool → V
  | [] => ⟨1,0,0,0,0⟩
  | b::bs =>
    let y := power x bs
    if b then times (times y y) x else times y y

def bits := [true,false,false,true,false,true,true,true,false,true,true,true,true,true]

section
variable {R : Type*} [CommRing R] [Algebra K R]
def ev (t : R) (v : V) : R :=
  algebraMap K R v.a + algebraMap K R v.b*t + algebraMap K R v.c*t^2 +
  algebraMap K R v.d*t^3 + algebraMap K R v.e*t^4

theorem mul_ev (t : R) (h : t^5=3) (x y : V) :
    ev t (times x y)=ev t x*ev t y := by
  simp only [ev,times,map_add,map_mul,map_ofNat]
  ring_nf
  simp only [show t^8=3*t^3 by rw [show (8:ℕ)=5+3 by decide,pow_add,h],
    show t^7=3*t^2 by rw [show (7:ℕ)=5+2 by decide,pow_add,h],
    show t^6=3*t by rw [pow_succ,h],h]
  ring

theorem pow_ev (t : R) (h : t^5=3) (x : V) (l : List Bool) :
    ev t (power x l)=(ev t x)^(code l) := by
  induction l with
  | nil => simp [ev,power,code]
  | cons b l ih =>
    cases b <;> simp [power,code,mul_ev t h,ih,pow_add,two_mul]

theorem logs (t : R) (h : t^5=3) :
    (1+t+t^3)^16105=1+66*t+44*t^2+22*t^3+22*t^4 ∧
    (1+2*t-t^2-t^3)^16105=1+22*t+66*t^2+44*t^4 := by
  let a : V := ⟨1,1,0,1,0⟩
  let b : V := ⟨1,2,-1,-1,0⟩
  have h1 : power a bits=⟨1,66,44,22,22⟩ := by decide +kernel
  have h2 : power b bits=⟨1,22,66,0,44⟩ := by decide +kernel
  have ha := pow_ev t h a bits
  have hb := pow_ev t h b bits
  rw [h1,show code bits=16105 by decide] at ha
  rw [h2,show code bits=16105 by decide] at hb
  have ea : ev t a=1+t+t^3 := by simp [ev,a]
  have eb : ev t b=1+2*t-t^2-t^3 := by simp [ev,b,map_ofNat]; ring
  rw [← ea,← eb,← ha,← hb]
  simp [ev,map_ofNat]
end

theorem independent : ∀ x y : ZMod 11, 4*x+6*y=0 → 2*x=0 → x=0 ∧ y=0 := by
  decide +kernel

#print axioms mod11
#print axioms inverses
#print axioms logs
#print axioms independent
end ThreeEqual
