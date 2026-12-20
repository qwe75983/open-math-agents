import GapSeries

/-! An integral obstruction to three simultaneous interpolation identities.
All congruences also hold at composite moduli. No inverse of a determinant
modulo m is needed. -/
namespace CenterGap
open AllGaps
set_option maxHeartbeats 3000000

def obstruction (t s D E : ℤ) : ℤ :=
  5*t^5*E^2-4*(t^5-64*s)*D^2

theorem both_even (t s a b : ℤ) (ht : t%2=1)
    (he : 5*t^5*a^2=(t^5-64*s)*b^2) : 2 ∣ a ∧ 2 ∣ b := by
  have h8 := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h8
  rw [show (64:ZMod 8)=0 by decide,zero_mul,sub_zero] at h8
  have h10 : (t:ZMod 8)^5 * (t:ZMod 8)^5 = 1 := by
    rw [← mul_pow,← sq,GapSeries.odd_sq t ht,one_pow]
  have hs : 5*(a:ZMod 8)^2=(b:ZMod 8)^2 := by
    calc
      _ = (t:ZMod 8)^5 * (5*(t:ZMod 8)^5*(a:ZMod 8)^2) := by
        linear_combination -5*(a:ZMod 8)^2*h10
      _ = _ := by rw [h8,← mul_assoc,h10,one_mul]
  have tab : ∀ x y : ZMod 8, 5*x^2=y^2 → 4*x=0 ∧ 4*y=0 := by decide +kernel
  have aux (z : ℤ) (hz : 4*(z:ZMod 8)=0) : 2 ∣ z := by
    have h : (8:ℤ) ∣ 4*z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hz)
    omega
  exact ⟨aux a (tab _ _ hs).1,aux b (tab _ _ hs).2⟩

theorem descent (t s a b : ℤ) (ht : t%2=1)
    (he : 5*t^5*a^2=(t^5-64*s)*b^2) : b=0 := by
  by_contra h
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both_even t s a b ht he
  rw [hx,hy] at he
  have h' : 5*t^5*x^2=(t^5-64*s)*y^2 := by linarith only [he]
  have e := descent t s x y ht h'
  omega
termination_by b.natAbs
decreasing_by omega

theorem nonzero (t s D E : ℤ) (ht : t%2=1) (hd : D≠0) : obstruction t s D E ≠ 0 := by
  intro h
  apply hd
  have h' : 5*t^5*E^2=(t^5-64*s)*(2*D)^2 := by
    unfold obstruction at h
    linarith only [h]
  have := descent _ _ _ _ ht h'
  omega

theorem reduced (t p q n s m : ℤ) (hm : m ∣ p)
    (he : 5*L t p q n=4*t^5+1024*s) :
    m ∣ 5*t*((n^2+q^2+t^2)^2+(2*n*q)^2)-4*(t^5-64*s) := by
  apply dvd_trans hm
  refine ⟨20*n^3*q+20*n*p^2*q+20*n*q^3+60*n*q*t^2-5*p^3*t+
    p*(-30*n^2*t-30*q^2*t-10*t^3),?_⟩
  unfold L at he
  dsimp only at he
  linarith only [he]

theorem combine (t p q n s m D E : ℤ) (hm : m ∣ p)
    (he : 5*L t p q n=4*t^5+1024*s)
    (hx : m ∣ D*(n^2+q^2+t^2)-t^2*E) (hy : m ∣ D*n*q) :
    m ∣ obstruction t s D E := by
  have a := dvd_mul_of_dvd_right (reduced _ _ _ _ _ _ hm he) (D^2)
  have b := dvd_mul_of_dvd_right hx (5*t*(D*(n^2+q^2+t^2)+t^2*E))
  have c := dvd_mul_of_dvd_right hy (20*t*D*n*q)
  convert dvd_sub (dvd_sub a b) c using 1 <;> try rfl
  unfold obstruction
  ring

def det (a b c d h : ℤ) := (a*d-b*c)*h
def num (a b c d h r w : ℤ) := det a b c d h + h*((d-c)*r+(a-b)*w)

theorem three_rows (t p q n s m a b c d h r w : ℤ) (hm : m ∣ p)
    (he : 5*L t p q n=4*t^5+1024*s)
    (h0 : m ∣ a*n^2+b*q^2-t^2*r) (h1 : m ∣ h*n*q)
    (h2 : m ∣ c*n^2+d*q^2-t^2*w) :
    m ∣ obstruction t s (det a b c d h) (num a b c d h r w) := by
  apply combine t p q n s m _ _ hm he
  · have hz := dvd_add (dvd_mul_of_dvd_right h0 (h*(d-c))) (dvd_mul_of_dvd_right h2 (h*(a-b)))
    convert hz using 1 <;> try rfl
    unfold num det
    ring
  · convert dvd_mul_of_dvd_right h1 (a*d-b*c) using 1 <;> try rfl
    unfold det
    ring

theorem bound (t p q n s m a b c d h r w : ℤ) (hm : m ∣ p)
    (ht : t%2=1) (hd : det a b c d h ≠ 0)
    (he : 5*L t p q n=4*t^5+1024*s)
    (h0 : m ∣ a*n^2+b*q^2-t^2*r) (h1 : m ∣ h*n*q)
    (h2 : m ∣ c*n^2+d*q^2-t^2*w) :
    |m| ≤ |obstruction t s (det a b c d h) (num a b c d h r w)| := by
  have hm' := three_rows _ _ _ _ _ _ _ _ _ _ _ _ _ hm he h0 h1 h2
  have hne := nonzero t s _ (num a b c d h r w) ht hd
  have hc := Int.natAbs_le_of_dvd_ne_zero hm' hne
  simpa only [Int.natCast_natAbs] using (show (m.natAbs : ℤ) ≤
    ((obstruction t s (det a b c d h) (num a b c d h r w)).natAbs : ℤ) by exact_mod_cast hc)

#print axioms descent
#print axioms nonzero
#print axioms reduced
#print axioms three_rows
#print axioms bound
end CenterGap
