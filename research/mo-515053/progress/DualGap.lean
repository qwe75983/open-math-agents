import CenterGap

/-! Algebraic checks for the complementary growth argument.
No asymptotic estimate, rank theorem, or finiteness theorem is assumed here. -/
namespace DualGap
set_option maxHeartbeats 2200000

theorem two_relations (p n q c : ℝ)
    (he : 4*p*(n*q)*(q^2+n^2)-q^4-6*n^2*q^2-n^4+4*p^3*(n*q)-
      6*p^2*n^2-6*p^2*q^2+12*p*n*q-2*q^2-2*n^2-p^4-2*p^2+c=0) :
    let U := (n+q)^2+(p-1)^2
    let V := n^2-q^2
    let W := (n-q)^2+(p+1)^2
    (p+1)*W^2-(p-1)*U^2=2*c+8*p^4+16*p^2+2 ∧
    V^2=(U-(p-1)^2)*(W-(p+1)^2) := by
  dsimp only
  constructor
  · linear_combination -2*he
  · ring

theorem main_error (p w U W K : ℝ) (hw : (p-1)*w^4=p+1)
    (hn : (p+1)*W^2-(p-1)*U^2=K) :
    (p-1)*(U-w^2*W)*(U+w^2*W) = -K := by
  linear_combination -hn - W^2*hw

theorem correction (p w : ℝ) (hw : (p-1)*w^4=p+1) (hp : p+1≠0) :
    let r := -(p+1)^2/2
    let s := -(p-1)^3/(2*(p+1))
    2*w*(r*w+s*w^3) = -(w^2*(p+1)^2+(p-1)^2) := by
  dsimp only
  apply mul_left_cancel₀ hp
  field_simp
  linear_combination -(p-1)^2*hw

theorem second_error (p w U V W R : ℝ)
    (h : V^2=(U-(p-1)^2)*(W-(p+1)^2))
    (hr : 2*w*R= -(w^2*(p+1)^2+(p-1)^2)) :
    (V-w*W-R)*(V+w*W+R) =
      (U-w^2*W)*(W-(p+1)^2)+(p^2-1)^2-R^2 := by
  linear_combination h - W*hr

theorem contract (w a b c d e r s U V W : ℝ) (hw : w ≠ 0) :
    a*U+b*V+c*W-r*d-s*e =
      W*(a*w^2+b*w+c)+r*(b*w-d)+s*w^2*(b*w-e/w^2)+
        a*(U-w^2*W)+b*(V-w*W-(r*w+s*w^3)) := by
  field_simp
  ring

/-- The only critical values of v(y²+v²)²-u(x²+u²)² cannot be attained. -/
theorem no_critical (u v s : ℤ) (hu : 1 ≤ u) (hv : u < v) (hs : s=1 ∨ s= -1)
    (i j : ℤ) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) :
    5*(i*v^5-j*u^5) ≠ 4*(v^5-u^5-4*s) := by
  have h : 31 ≤ v^5-u^5 := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ u+1 by omega) (show u+1 ≤ v by omega) 5
    have a := pow_le_pow_right₀ hu (show 1 ≤ 2 by decide)
    have b := pow_le_pow_right₀ hu (show 1 ≤ 3 by decide)
    have c := pow_le_pow_right₀ hu (show 1 ≤ 4 by decide)
    linarith only [h1,a,b,c,hu]
  have pos : 0 < u^5 := by positivity
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    rcases hs with rfl|rfl <;> intro he <;> linarith

theorem curve (a b c d u v s : ℤ) (hu : u=a-b) (hv : v=c-d)
    (he : a^5+d^5-b^5-c^5=s) :
    5*(v*((c+d)^2+v^2)^2-u*((a+b)^2+u^2)^2) =
    4*(v^5-u^5-4*s) := by
  subst u v
  linear_combination -16*he

/-- No affine critical point, even over the complex numbers. -/
theorem smooth_affine (u v s : ℤ) (hu : 1 ≤ u) (hv : u < v) (hs : s=1 ∨ s= -1)
    (x y : ℂ)
    (he : 5*((v:ℂ)*(y^2+(v:ℂ)^2)^2-(u:ℂ)*(x^2+(u:ℂ)^2)^2) =
      4*((v:ℂ)^5-(u:ℂ)^5-4*(s:ℂ))) :
    (u:ℂ)*x*(x^2+(u:ℂ)^2) ≠ 0 ∨ (v:ℂ)*y*(y^2+(v:ℂ)^2) ≠ 0 := by
  by_contra! hh
  have aux (k : ℤ) (z : ℂ) (hk : 0 < k) (h : (k:ℂ)*z*(z^2+(k:ℂ)^2)=0) :
      ∃ i : ℤ, (i=0 ∨ i=1) ∧ (k:ℂ)*(z^2+(k:ℂ)^2)^2=(i:ℂ)*(k:ℂ)^5 := by
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rcases mul_eq_zero.mp h with h1|h2
    · have := (mul_eq_zero.mp h1).resolve_left hn
      exact ⟨1,Or.inr rfl,by rw [this,Int.cast_one]; ring⟩
    · exact ⟨0,Or.inl rfl,by rw [h2,Int.cast_zero]; ring⟩
  obtain ⟨j,hj,hx⟩ := aux u x (by omega) hh.1
  obtain ⟨i,hi,hy⟩ := aux v y (by omega) hh.2
  rw [hx,hy] at he
  exact no_critical u v s hu hv hs i j hi hj (by exact_mod_cast he)

#print axioms curve
#print axioms smooth_affine

#print axioms two_relations
#print axioms main_error
#print axioms correction
#print axioms second_error
#print axioms contract
#print axioms no_critical
end DualGap
