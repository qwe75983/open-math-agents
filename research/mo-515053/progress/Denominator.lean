import Mathlib

/-! Rational points on a cubic with two integral coefficients. We only use
algebraic identities, not a torsion classification or a group law. -/
namespace Denominator
set_option maxHeartbeats 3000000

def F (a b x y : ℤ) := x^2+a*x*y+b*y^2

def Lift (a b x y : ℤ) : Prop := ∃ r : ℚ, r^2 = ((x*y*F a b x y : ℤ) : ℚ)

def Points (a b : ℤ) (n : ℕ) : Prop :=
  ∃ x y : ℤ, x%2=1 ∧ y≠0 ∧ (2:ℤ)^n ∣ y ∧ Lift a b x y

def Many (a b : ℤ) := ∀ n : ℕ, Points a b n

theorem real_point (a b x y : ℤ) (hy : y≠0) (h : Lift a b x y) :
    ∃ z : ℚ, z^2=((x:ℚ)/y)*(((x:ℚ)/y)^2+(a:ℚ)*((x:ℚ)/y)+b) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r/(y:ℚ)^2,?_⟩
  unfold F at hr
  push_cast at hr
  have h' : (y:ℚ)≠0 := by exact_mod_cast hy
  rw [div_pow,hr]
  field_simp

theorem quartic (a b x y : ℤ) :
    F a b ((x^2-b*y^2)^2) (4*x*y*F a b x y) =
    (x^4+2*a*x^3*y+6*b*x^2*y^2+2*a*b*x*y^3+b^2*y^4)^2 := by
  unfold F
  ring

theorem advance (a b : ℤ) (ha : a%2=0) (hb : b%2=0) (n : ℕ)
    (h : Points a b n) : Points a b (n+1) := by
  obtain ⟨x,y,hx,hy,hd,r,hr⟩ := h
  let z := x^2-b*y^2
  let w := 4*x*y*F a b x y
  have hz : z%2=1 := by
    unfold z
    simp [sq, Int.sub_emod, Int.mul_emod,hx,hb]
  have hf : F a b x y %2=1 := by
    simp [F,sq,Int.add_emod,Int.mul_emod,hx,ha,hb]
  have hw : w≠0 := by
    unfold w
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) hy) (by omega)
  refine ⟨z^2,w,by simp [sq,Int.mul_emod,hz],hw,?_,?_⟩
  · obtain ⟨k,hk⟩ := hd
    refine ⟨2*x*k*F a b x y,?_⟩
    unfold w
    rw [hk,pow_succ]
    ring
  · let t := x^4+2*a*x^3*y+6*b*x^2*y^2+2*a*b*x*y^3+b^2*y^4
    have ht : F a b (z^2) w=t^2 := quartic a b x y
    refine ⟨2*r*z*t,?_⟩
    rw [ht]
    unfold w
    push_cast at hr ⊢
    simp only [mul_pow,hr]
    ring

theorem many (a b : ℤ) (ha : a%2=0) (hb : b%2=0) (h : Points a b 0) : Many a b := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact advance a b ha hb n ih

theorem start (a b P R Q m i j : ℤ) (ha : a%2=0) (hb : b%2=0)
    (hn : Q^2=P*F a b P (R^2))
    (hm : m≠0) (hi : P^2-b*R^4=m*i) (hj : 2*Q*R=m*j)
    (ho : i%2=1) (hz : j≠0) : Many a b := by
  apply many a b ha hb
  refine ⟨i^2,j^2,by simp [sq,Int.mul_emod,ho],pow_ne_zero 2 hz,
    by simp,?_⟩
  let t := P^4+2*a*P^3*(R^2)+6*b*P^2*(R^2)^2+2*a*b*P*(R^2)^3+b^2*(R^2)^4
  have ht : m^4*F a b (i^2) (j^2)=t^2 := by
    have eq := quartic a b P (R^2)
    have h1 : (P^2-b*(R^2)^2)^2=m^2*i^2 := by
      rw [show (R^2)^2=R^4 by ring,hi,mul_pow]
    have h2 : 4*P*R^2*F a b P (R^2)=m^2*j^2 := by
      rw [← mul_pow,← hj]
      linear_combination -4*R^2*hn
    rw [h1,h2] at eq
    change _ = t^2 at eq
    rw [← eq]
    unfold F
    ring
  refine ⟨(i:ℚ)*j*t/(m:ℚ)^2,?_⟩
  have h' : (m:ℚ)≠0 := by exact_mod_cast hm
  have hh := congrArg (fun z : ℤ => (z:ℚ)) ht
  push_cast at hh ⊢
  rw [div_pow,mul_pow,mul_pow,← hh]
  field_simp

#print axioms real_point
#print axioms start
end Denominator
