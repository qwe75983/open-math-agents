import IntegralTarget

namespace Denominator

def chart (a b : ℤ) : Set ℚ :=
  {r | ∃ z : ℚ, z^2=r*(r^2+(a:ℚ)*r+b)}

theorem strip (n : ℕ) (x y : ℤ) (hx : x%2=1) (h : (2:ℤ)^n ∣ x*y) :
    (2:ℤ)^n ∣ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨k,hk⟩ := h
    have hy : y%2=0 := by
      have h0 : (x*y)%2=0 := by rw [hk];simp [Int.mul_emod]
      rw [Int.mul_emod,hx] at h0
      omega
    have he : y=2*(y/2) := by omega
    have hw : (2:ℤ)^n ∣ x*(y/2) := by
      refine ⟨k,?_⟩
      linarith only [hk,congrArg (fun z : ℤ => x*z) he]
    obtain ⟨l,hl⟩ := ih _ hw
    exact ⟨l,by linarith only [hl,he]⟩

theorem unbounded (a b : ℤ) (h : Many a b) (n : ℕ) :
    ∃ r ∈ chart a b, 2^n ∣ r.den := by
  obtain ⟨x,y,hx,hy,hd,hl⟩ := h n
  let r := (x:ℚ)/y
  refine ⟨r,real_point a b x y hy hl,?_⟩
  have eq : x*(r.den:ℤ)=r.num*y := by
    have h1 : (x:ℚ)/y=(r.num:ℚ)/r.den := (Rat.num_div_den r).symm
    have h2 := (div_eq_div_iff (by exact_mod_cast hy : (y:ℚ)≠0)
      (by exact_mod_cast r.den_ne_zero : (r.den:ℚ)≠0)).mp h1
    exact_mod_cast h2
  have h3 := strip n x r.den hx (by rw [eq]; exact dvd_mul_of_dvd_right hd _)
  exact_mod_cast h3

theorem infinite_chart (a b : ℤ) (h : Many a b) : (chart a b).Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := (hf.image Rat.den).bddAbove
  obtain ⟨r,hr,hd⟩ := unbounded a b h N
  have h1 : r.den ≤ N := hN (Set.mem_image_of_mem _ hr)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero r.den_ne_zero) hd
  have h3 := Nat.lt_two_pow_self (n:=N)
  omega

#print axioms unbounded
#print axioms infinite_chart
end Denominator
