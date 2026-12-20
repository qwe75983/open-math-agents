import Mathlib

/-! Jacobi obstructions for every pair of signed sums, with no linear-sum hypothesis. -/
open scoped NumberTheorySymbols
namespace GlobalJacobi
set_option maxHeartbeats 1400000

def N (u v : ℤ) : ℤ := (u^5+v^5+4)/5

theorem representation (a b c d u v : ℤ) (hu : u=a+b) (hv : v=c+d)
    (hf : a^5+b^5+c^5+d^5=1) :
    N u v = u*(a^2+b^2)^2 + v*(c^2+d^2)^2 ∧ 5*N u v=u^5+v^5+4 := by
  subst u v
  have h : (a+b)^5+(c+d)^5+4 = 5*((a+b)*(a^2+b^2)^2+(c+d)*(c^2+d^2)^2) := by
    linear_combination -4*hf
  unfold N
  omega

theorem forced (u v X Y : ℤ) (p : ℕ) (hp : p.Prime)
    (hj : J(-u*v | p) = -1) (hd : (p:ℤ) ∣ u*X^2+v*Y^2) :
    (p:ℤ) ∣ X ∧ (p:ℤ) ∣ Y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 : (p:ℤ) ∣ (u*X)^2-(-u*v)*Y^2 := by
    rw [show (u*X)^2-(-u*v)*Y^2=u*(u*X^2+v*Y^2) by ring]
    exact dvd_mul_of_dvd_right hd _
  have h2 : (p:ℤ) ∣ (v*Y)^2-(-u*v)*X^2 := by
    rw [show (v*Y)^2-(-u*v)*X^2=v*(u*X^2+v*Y^2) by ring]
    exact dvd_mul_of_dvd_right hd _
  exact ⟨(jacobiSym.prime_dvd_of_eq_neg_one hj h2).2,
         (jacobiSym.prime_dvd_of_eq_neg_one hj h1).2⟩

theorem obstruction (u v X Y c : ℤ) (m : ℕ)
    (hc : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p:ℤ) ∣ c)
    (h : u*X^2+v*Y^2=(m:ℤ)*c) : J(-u*v | m) ≠ -1 := by
  intro hj
  have hm : m ≠ 0 := by intro h0; rw [h0,jacobiSym.zero_right] at hj; contradiction
  obtain ⟨p,hp,hd,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hn := hc p hp hd
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hdiv : (p:ℤ) ∣ u*X^2+v*Y^2 := by
    rw [h]; exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := forced u v X Y p hp he hdiv
  obtain ⟨q,hq⟩ := hd
  have hh : (p:ℤ)*(u*x^2+v*y^2)=(q:ℤ)*c := by
    rw [hx,hy,hq,Nat.cast_mul] at h
    apply mul_left_cancel₀ hp'.ne_zero
    linear_combination h
  have hq' : p ∣ q := by
    have hq'' := (hp'.dvd_mul.mp (show (p:ℤ) ∣ (q:ℤ)*c from ⟨_,hh.symm⟩)).resolve_right hn
    exact_mod_cast hq''
  obtain ⟨r,hr⟩ := hq'
  have hmr : m = p^2*r := by rw [hq,hr]; ring
  have hr' : r ≠ 0 := by intro h0; simp [hmr,h0] at hm
  have hrm : r < m := by
    rw [hmr]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr') (by nlinarith [hp.two_le])
  have hn' : u*x^2+v*y^2=(r:ℤ)*c := by
    rw [hr,Nat.cast_mul,mul_assoc] at hh
    exact mul_left_cancel₀ hp'.ne_zero hh
  apply obstruction u v x y c r (fun l hl hd' => hc l hl
    (dvd_trans hd' (by rw [hmr]; exact dvd_mul_left _ _))) hn'
  rw [hmr,jacobiSym.mul_right' _ (pow_ne_zero 2 hp.ne_zero) hr',
      jacobiSym.pow_right,he] at hj
  norm_num at hj
  simpa only [neg_mul] using hj
termination_by m
decreasing_by exact hrm

theorem original (a b c d u v : ℤ) (hu : u=a+b) (hv : v=c+d)
    (hf : a^5+b^5+c^5+d^5=1) (m : ℕ) (k : ℤ)
    (he : N u v = (m:ℤ)*k) (hc : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p:ℤ) ∣ k) :
    J(-u*v | m) ≠ -1 :=
  obstruction u v (a^2+b^2) (c^2+d^2) k m hc
    ((representation a b c d u v hu hv hf).1.symm.trans he)
#print axioms original

theorem three_mod_four (a b c d u v : ℤ) (hu : u=a+b) (hv : v=c+d)
    (hf : a^5+b^5+c^5+d^5=1) (p : ℕ) (hp : p.Prime) (hp3 : p%4=3)
    (hd : (p:ℤ) ∣ u^5+v^5+4) : J(-u*v | p) ≠ -1 := by
  intro hj
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨he,hk⟩ := representation a b c d u v hu hv hf
  rw [← hk] at hd
  have h5 : ¬(p:ℤ) ∣ 5 := by
    intro h
    have h' : p ∣ 5 := by exact_mod_cast h
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h' with h'|h' <;> omega
  have hN := (hp'.dvd_mul.mp hd).resolve_left h5
  rw [he] at hN
  have ht : J(-1 | p) = -1 := by
    rw [jacobiSym.mod_right _ (show Odd p by rw [Nat.odd_iff]; omega)]
    change J(-1 | p%4) = -1
    rw [hp3]; norm_num
  have hx := (forced _ _ _ _ p hp hj hN).1
  rw [show a^2+b^2=a^2-(-1)*b^2 by ring] at hx
  obtain ⟨ha,hb⟩ := jacobiSym.prime_dvd_of_eq_neg_one ht hx
  have hz : (p:ℤ) ∣ -u*v := dvd_mul_of_dvd_left (dvd_neg.mpr (hu ▸ dvd_add ha hb)) _
  have hh := jacobiSym.mod_left' (b:=p) (a₁ := -u*v) (a₂ := 0)
    (by rw [Int.emod_eq_zero_of_dvd hz,Int.zero_emod])
  rw [hh,jacobiSym.zero_left hp.one_lt] at hj
  contradiction

theorem forbidden_pair (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1)
    (p : ℕ) (hp : p.Prime) (hp3 : p%4=3) (s t : ℤ)
    (hm : (p:ℤ) ∣ s^5+t^5+4) (hj : J(-s*t | p) = -1)
    (h1 : a+b ≡ s [ZMOD (p:ℤ)]) (h2 : c+d ≡ t [ZMOD (p:ℤ)]) : False := by
  have h := ((h1.pow 5).add (h2.pow 5)).add (.refl 4)
  have hd : (p:ℤ) ∣ (a+b)^5+(c+d)^5+4 := by
    rw [Int.dvd_iff_emod_eq_zero,show ((a+b)^5+(c+d)^5+4)%(p:ℤ) =
        (s^5+t^5+4)%(p:ℤ) from h]
    exact Int.emod_eq_zero_of_dvd hm
  apply three_mod_four a b c d _ _ rfl rfl hf p hp hp3 hd
  exact (jacobiSym.mod_left' (b:=p) (h1.neg.mul h2)).trans hj

theorem mod47 (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1)
    (hl : (a+b+c+d)%47=31) : (a+b)%47 ≠ 43 := by
  intro h
  apply forbidden_pair a b c d hf 47 (by norm_num) (by decide) (-4) 35
    (by decide) (by norm_num)
  all_goals unfold Int.ModEq; norm_num; omega

theorem mod7 (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1)
    (hl : (a+b+c+d)%7=6) : (a+b)%7 ≠ 3 := by
  intro h
  apply forbidden_pair a b c d hf 7 (by norm_num) (by decide) 3 3
    (by decide) (by norm_num)
  all_goals unfold Int.ModEq; norm_num; omega

theorem prime_once (a b c d u v k : ℤ) (hu : u=a+b) (hv : v=c+d)
    (hf : a^5+b^5+c^5+d^5=1) (p : ℕ) (hp : p.Prime)
    (hk : N u v=(p:ℤ)*k) (hc : ¬(p:ℤ) ∣ k) : J(-u*v | p) ≠ -1 := by
  apply original a b c d u v hu hv hf p k hk
  intro l h hd
  rw [(Nat.prime_dvd_prime_iff_eq h hp).mp hd]
  exact hc

theorem example31 (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1)
    (hl : a+b+c+d=31) : a+b ≠ -5 := by
  intro h
  exact prime_once a b c d (-5) 36 77023 h.symm (by omega) hf 157 (by norm_num)
    (by unfold N; decide) (by decide) (by norm_num)

theorem example29 (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1)
    (hl : a+b+c+d= -29) : a+b ≠ 8 := by
  intro h
  exact prime_once a b c d 8 (-37) (-33893) h.symm (by omega) hf 409 (by norm_num)
    (by unfold N; decide) (by decide) (by norm_num)

#print axioms three_mod_four
#print axioms mod7
#print axioms mod47
#print axioms example31
#print axioms example29
end GlobalJacobi

