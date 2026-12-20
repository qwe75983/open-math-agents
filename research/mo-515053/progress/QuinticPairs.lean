import Mathlib

/-!
# Four signed fifth powers summing to 1
Necessary conditions and a family of modular false positives for the case
where the linear sum is also 1. No conclusion of general nonexistence.

The first section includes the gap estimates needed from the earlier local work.
The main theorems are FifthPairs.balanced, FifthPairs.no_two_zero,
FifthPairs.lift_family, and FifthPairs.gap_filters.
-/
namespace FifthPairs.GapData

def R (p q n : ℤ) : ℤ :=
  let P := p*q
  let S := p^2+q^2
  (-4)*P^2+4*P*S*n+4*P*n^3+12*P*n-S^2-6*S*n^2-2*S-n^4-2*n^2+51

theorem transform (a b c d : ℤ) (hl : a+d+1=b+c)
    (he : a^5+d^5+1=b^5+c^5) :
    R (2*(a-b)+1) (2*(a-c)+1) (2*(b+c)-1) = 0 := by
  have hd : d=b+c-a-1 := by omega
  subst d
  unfold R
  dsimp only
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination 256 * he

theorem main_relation (p q n g S : ℤ) (he : R p q n = 0)
    (eg : g=4*p*q-n) (es : S=p^2+q^2) :
    4*g*n^3 + 4*S*g*n + 10*g*n + 3*n^2 + 204 =
      4*S^2 + 20*S*n^2 + 8*S + g^2 := by
  subst g S
  unfold R at he
  dsimp only at he
  linear_combination 4 * he

theorem basic_bounds (p q n g S : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (eg : g=4*p*q-n) (es : S=p^2+q^2) (he : R p q n = 0) :
    0 < g ∧ g*n < 5*S ∧ g < 5*n := by
  have h := main_relation p q n g S he eg es
  have hS : 18 ≤ S := by nlinarith [sq_nonneg (p-3),sq_nonneg (q-3)]
  have hn' : 11 ≤ n := by omega
  have gn : 0 < g := by
    by_contra! hneg
    have hg1 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ n^3 by positivity)
    have hg2 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ S*n by positivity)
    have hg3 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ n by omega)
    have hc := mul_le_mul_of_nonneg_right hS (sq_nonneg n)
    nlinarith only [h,hS,hg1,hg2,hg3,hc,sq_nonneg S,sq_nonneg g,sq_nonneg n,
      show (121:ℤ) ≤ n^2 by nlinarith]
  have hgs : g ≤ 2*S := by nlinarith [sq_nonneg (p-q)]
  have small : g*n < 5*S := by
    by_contra! hl
    have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg n)
    have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ S by omega)
    have h3 := pow_le_pow_left₀ gn.le hgs 2
    nlinarith only [h,h1,h2,h3,hl,hS,sq_nonneg S,sq_nonneg n]
  have gs : g < 5*n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ n by omega)
    nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ q by omega),
      sq_nonneg (n-p-q), mul_nonneg (show 0 ≤ n-p-q by omega) (show 0 ≤ p+q by omega)]
  exact ⟨gn,small,gs⟩

end FifthPairs.GapData

namespace FifthPairs
def pairs (a b c d : ℤ) := (a+b)*(c+d)*(a+c)*(b+d)*(a+d)*(b+c)
def elem2 (a b c d : ℤ) := a*b+a*c+a*d+b*c+b*d+c*d
def cubic (a b c d : ℤ) := a*b*c+a*b*d+a*c*d+b*c*d-(a+b+c+d)*elem2 a b c d

set_option maxHeartbeats 1600000 in
theorem square_id (a b c d s : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) :
    5*(2*cubic a b c d+s^3)^2+20*pairs a b c d = s^6+4*s := by
  subst s
  unfold cubic elem2 pairs
  linear_combination (4*(a+b+c+d))*hf

theorem between {x k : ℤ} (lo : k^2 < x^2) (hi : x^2 < (k+1)^2) : False := by
  have h : |x|^2 = x^2 := sq_abs x
  rcases le_or_gt |x| k with e|e
  · have hb := pow_le_pow_left₀ (abs_nonneg x) e 2
    omega
  · have hk : 0 ≤ k := by nlinarith
    have hb := pow_le_pow_left₀ (show 0 ≤ k+1 by omega) (show k+1 ≤ |x| by omega) 2
    omega

theorem square_product_bound (a b c d s m : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) (hpos : 0 < s^6+4*s)
    (he : pairs a b c d= -(m^2)) : 20*|m|+5 ≤ s^6+4*s := by
  have h := square_id a b c d s hs hf
  rw [he] at h
  by_contra! hu
  exact between (x := 2*cubic a b c d+s^3) (k := 2*|m|)
    (by nlinarith only [h,hpos,sq_abs m]) (by nlinarith only [h,hu,sq_abs m])

def adj (u : ℤ) := u*(u+1)

theorem gap_square (a b c d : ℤ) (hl : a+d+1=b+c) (he : a^5+d^5+1=b^5+c^5) :
    (2*cubic (-a) b c (-d)+1)^2 =
      adj (a-b)*adj (a-c)*((2*(b+c)-1)^2-1)+1 := by
  have h := square_id (-a) b c (-d) 1 (by omega) (by linarith)
  have hd : d=b+c-a-1 := by omega
  have ht : 4*pairs (-a) b c (-d) = -(adj (a-b)*adj (a-c)*((2*(b+c)-1)^2-1)) := by
    rw [hd]
    unfold pairs adj
    ring
  linarith only [h,ht]

theorem no_square_aux (x n m : ℤ) (hm : 2 ≤ m) (hn : m < 2*n)
    (he : x^2=m^2*(n^2-1)+1) : False := by
  apply between (x := x) (k := m*n-1)
  · nlinarith only [he,mul_pos (show 0 < m by omega) (show 0 < 2*n-m by omega)]
  · nlinarith

end FifthPairs

namespace FifthPairs

def normF (x : ℤ) := x^2-x+1
def quad (a b c d : ℤ) := 1 - elem2 a b c d

theorem product_identity (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) : a*b*c*d=quad a b c d*cubic a b c d := by
  have hd : d=1-a-b-c := by omega
  subst d
  unfold quad cubic elem2
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination -hf

set_option maxHeartbeats 2000000 in
theorem norm_identity (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) :
    normF a * normF b * normF c * normF d =
    normF (quad a b c d)*(cubic a b c d + 1)^2 := by
  have e := product_identity a b c d hs hf
  let J := quad a b c d + a*b*c*d
  let L := cubic a b c d + 1
  have he : normF a * normF b * normF c * normF d = J^2-J*L+L^2 := by
    unfold J L normF quad cubic elem2
    have hd : d=1-a-b-c := by omega
    subst d
    ring
  rw [he,show J=quad a b c d*L by unfold J L; rw [e]; ring]
  unfold L normF
  ring

theorem norm_prime (p : ℕ) (hp : p.Prime) (x : ℤ) (hd : (p : ℤ) ∣ normF x) :
    p=3 ∨ 3 ∣ p-1 := by
  by_contra! hn
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  unfold normF at h
  push_cast at h
  let y : ZMod p := -(x : ZMod p)
  have hy : y^2+y+1=0 := by unfold y; linear_combination h
  have hpow : y^3=1 := by linear_combination (y-1)*hy
  have hne : y ≠ 0 := fun hz => by simp [hz] at hpow
  have hc : Nat.Coprime 3 (p-1) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hn.2
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime
    (hc.of_dvd_right (ZMod.orderOf_dvd_card_sub_one hne))
  rw [hpow,one_pow] at hm
  rw [← hm] at hy
  have hthree : (3 : ZMod p)=0 := by linear_combination hy
  have dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hthree)
  exact hn.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp dvd)

theorem prime_filter (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ cubic a b c d+1) : p=3 ∨ 3 ∣ p-1 := by
  have hh : (p : ℤ) ∣ normF a * normF b * normF c * normF d := by
    rw [norm_identity a b c d hs hf, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  simp only [hp'.dvd_mul] at hh
  rcases hh with ((h|h)|h)|h <;> exact norm_prime p hp _ h

theorem mod9_filter (a b c d : ℤ) (hs : a+b+c+d=1) (hf : a^5+b^5+c^5+d^5=1) :
    (cubic a b c d + 1 : ℤ) % 9 = 1 ∨ (cubic a b c d + 1 : ℤ) % 9 = 6 := by
  have tab : ∀ x y z : ZMod 9, let t := 1-x-y-z
      x^5+y^5+z^5+t^5=1 →
      let L := x*y*z+x*y*t+x*z*t+y*z*t-(x*y+x*z+x*t+y*z+y*t+z*t)+1
      L=1 ∨ L=6 := by decide +kernel
  have hd : d=1-a-b-c := by omega
  have hf' := congrArg (fun z : ℤ => (z : ZMod 9)) hf
  rw [hd] at hf'
  push_cast at hf'
  have h := tab a b c hf'
  have hh : ((cubic a b c d + 1 : ℤ) : ZMod 9) = 1 ∨
      ((cubic a b c d + 1 : ℤ) : ZMod 9) = 6 := by
    unfold cubic elem2
    rw [hs,one_mul,hd]
    push_cast
    exact h
  rcases hh with h|h
  · left
    have ht : (9:ℤ) ∣ cubic a b c d+1-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (cubic a b c d+1-1) 9).mp
      rw [Int.cast_sub,h]
      simp
    omega
  · right
    have ht : (9:ℤ) ∣ cubic a b c d+1-6 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (cubic a b c d+1-6) 9).mp
      rw [Int.cast_sub,h]
      simp
    omega
end FifthPairs

namespace FifthPairs

theorem one_mod_three (n : ℕ) (h : 0 < n)
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → 3 ∣ p-1) : n % 3 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n=1
    · simp [hu]
    obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hu
    have hpr := hd p hp hdp
    have hpl := hp.two_le
    have hp1 : p % 3 = 1 := by omega
    obtain ⟨r,hr⟩ := hdp
    have hr' : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at hr; omega)
    have hrn : r < n := by nlinarith
    have hi := ih r hrn hr' (fun t ht htr => hd t ht (hr ▸ dvd_mul_of_dvd_right htr p))
    rw [hr,Nat.mul_mod,hp1,hi]

theorem global_step (L : ℤ) (hpos : 0 < L)
    (hp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ L → p=3 ∨ 3 ∣ p-1)
    (h9 : L%9=1 ∨ L%9=6) : L%9=1 := by
  rcases h9 with e|e
  · exact e
  let r := L.toNat / 3
  have he : L=3*(r : ℤ) := by unfold r; omega
  have hr : r%3=1 := by
    apply one_mod_three r (by omega)
    intro p hpr hdiv
    have hdiv' : (p : ℤ) ∣ (r : ℤ) := by exact_mod_cast hdiv
    rcases hp p hpr (he ▸ dvd_mul_of_dvd_right hdiv' 3) with h|h
    · subst p
      omega
    · exact h
  omega

theorem nine_and_primes (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hprod : 0 < a*b*c*d) :
    9 ∣ cubic a b c d ∧ 9 ∣ a*b*c*d ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ cubic a b c d+1 → 3 ∣ p-1 := by
  have h := product_identity a b c d hs hf
  have hq : 0 < quad a b c d := by
    unfold quad elem2
    nlinarith only [congrArg (fun z : ℤ => z^2) hs,sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hpos : 0 < cubic a b c d+1 := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hq.le (show cubic a b c d ≤ 0 by omega)
    omega
  have hg := global_step _ hpos (prime_filter a b c d hs hf) (mod9_filter a b c d hs hf)
  have hc : 9 ∣ cubic a b c d := by omega
  refine ⟨hc,by rw [h]; exact dvd_mul_of_dvd_right hc _,?_⟩
  intro p hp hd
  rcases prime_filter a b c d hs hf p hp hd with he|he
  · subst p
    norm_num at hd
    omega
  · exact he

end FifthPairs

namespace FifthPairs

theorem multiple5 (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) : 5 ∣ cubic a b c d := by
  have tab : ∀ x y z : ZMod 5, let t := 1-x-y-z
      let T := x*y+x*z+x*t+y*z+y*t+z*t
      let C := x*y*z+x*y*t+x*z*t+y*z*t-T
      x*y*z*t=(1-T)*C → C=0 := by decide +kernel
  have hd : d=1-a-b-c := by omega
  have e := product_identity a b c d hs hf
  have h := congrArg (fun z : ℤ => (z : ZMod 5)) e
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  unfold quad at h
  unfold cubic elem2 at h ⊢
  rw [hs,one_mul,hd] at h ⊢
  push_cast at h ⊢
  exact tab a b c h

theorem multiple8 (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) : 8 ∣ cubic a b c d := by
  have tab : ∀ x y z : ZMod 8, let t := 1-x-y-z
      let T := x*y+x*z+x*t+y*z+y*t+z*t
      let C := x*y*z+x*y*t+x*z*t+y*z*t-T
      x*y*z*t=(1-T)*C → C=0 := by decide +kernel
  have hd : d=1-a-b-c := by omega
  have e := product_identity a b c d hs hf
  have h := congrArg (fun z : ℤ => (z : ZMod 8)) e
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  unfold quad at h
  unfold cubic elem2 at h ⊢
  rw [hs,one_mul,hd] at h ⊢
  push_cast at h ⊢
  exact tab a b c h

theorem package (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hprod : 0 < a*b*c*d) :
    360 ∣ cubic a b c d ∧ 360 ∣ a*b*c*d ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ cubic a b c d+1 → 3 ∣ p-1 := by
  obtain ⟨h9,_,hp⟩ := nine_and_primes a b c d hs hf hprod
  have h5 := multiple5 a b c d hs hf
  have h8 := multiple8 a b c d hs hf
  have hc : 360 ∣ cubic a b c d := by omega
  exact ⟨hc,by rw [product_identity a b c d hs hf]; exact dvd_mul_of_dvd_right hc _,hp⟩

theorem excluded_class (a b c d : ℤ) (hs : a+b+c+d=1)
    (hprod : 0 < a*b*c*d) (ha : 3 ∣ a) (hb : 3 ∣ b)
    (hc : 3 ∣ c+1) (hd : 3 ∣ d+1) : a^5+b^5+c^5+d^5 ≠ 1 := by
  intro hf
  have h := (nine_and_primes a b c d hs hf hprod).1
  have hz : (3:ℤ) ∣ cubic a b c d := by omega
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd (cubic a b c d) 3).2 hz
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).2 ha
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).2 hb
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c+1) 3).2 hc
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d+1) 3).2 hd
  unfold cubic elem2 at ht
  rw [hs,one_mul] at ht
  push_cast at ht h3 h4
  rw [h1,h2,eq_neg_of_add_eq_zero_left h3,eq_neg_of_add_eq_zero_left h4] at ht
  norm_num at ht

end FifthPairs

namespace FifthPairs

/-- Lift at 3 while preserving the other prime power conditions. -/
theorem root_any (m : ℕ) (hm : 0 < m) :
    ∃ r : ℤ, r%3=1 ∧ (m : ℤ) ∣ r^2*(r^2+2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : 3 ∣ m
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨r,hr,he⟩ := ih j (by omega) (by omega)
      have h1 : (3:ℤ) ∣ r-1 := by omega
      obtain ⟨k,hk⟩ := h1
      have hr' : 3 ∣ r*(r^2+3)-1 := by
        use k*(r^2+r+1)+r
        linear_combination (r^2+r+1)*hk
      have ht : 3 ∣ r^4+4*r^2+1 := by
        use k*(r^3+r^2+5*r+5)+2
        linear_combination (r^3+r^2+5*r+5)*hk
      refine ⟨r*(r^2+3),by omega,?_⟩
      rw [hj]
      push_cast
      have ident : (r*(r^2+3))^2*((r*(r^2+3))^2+2) =
          (r^4+4*r^2+1)*(r^2*(r^2+2))*((r^2+3)^2) := by ring
      rw [ident]
      exact dvd_mul_of_dvd_left (mul_dvd_mul ht he) _
    · by_cases ht : m%3=1
      · exact ⟨m,by omega,dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _⟩
      · refine ⟨-(m:ℤ),by omega,?_⟩
        rw [neg_sq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

theorem lift_family (m : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℤ, a+b+c+d=1 ∧ 1 < a*b*c*d ∧
      3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c+1 ∧ 3 ∣ d+1 ∧
      a < 0 ∧ 0 < b ∧ 0 < c ∧ d < 0 ∧
      c ≤ b ∧ b < -a ∧ 10*(2*(-a-b)+1)^2 < 2*(-a-c)+1 ∧
      (m : ℤ) ∣ a^5+b^5+c^5+d^5-1 := by
  obtain ⟨r,hr,he⟩ := root_any m hm
  let K := 3*(m:ℤ)*(r^2+2)
  have hm' : (1:ℤ) ≤ m := by omega
  have hk : 2 ≤ K ∧ -K < r ∧ r < K := by
    have hb : 3*(r^2+2) ≤ K := by
      unfold K
      nlinarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ r^2+2 by positivity)]
    constructor
    · nlinarith only [hb,sq_nonneg r]
    constructor <;> nlinarith only [hb,sq_nonneg (r-1),sq_nonneg (r+1)]
  have hk3 : 3 ∣ K := by unfold K; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hkm : (m:ℤ) ∣ K := by unfold K; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  let A := 1000*K^2+5*K
  let B := 1000*K^2+3*K+1-r
  let C := 3*K+1+r
  let D := K+1
  have hh : K ≤ K^2 := by nlinarith [hk.1]
  have hA : 2 ≤ A := by unfold A; omega
  have hB : 1 ≤ B := by unfold B; omega
  have hC : 1 ≤ C := by unfold C; omega
  have hD : 1 ≤ D := by unfold D; omega
  have hh1 : 1 < A*B*C*D := by
    have e : 2*1*1*1 ≤ A*B*C*D := by gcongr
    omega
  refine ⟨-A,B,C,-D,by unfold A B C D; ring,by linarith only [hh1],?_,?_,?_,?_,
    by omega,by omega,by omega,by omega,by unfold B C; omega,by unfold B A; omega,?_,?_⟩
  · unfold A
    have hz : 3 ∣ K^2 := dvd_pow hk3 (by decide)
    omega
  · unfold B
    have hz : 3 ∣ K^2 := dvd_pow hk3 (by decide)
    omega
  · unfold C; omega
  · unfold D; omega
  · have hbd : 2*(- -A-B)+1 ≤ 6*K := by unfold A B; omega
    have hp : 0 ≤ 2*(- -A-B)+1 := by unfold A B; omega
    have hsq := pow_le_pow_left₀ hp hbd 2
    unfold A B C at *
    nlinarith only [hsq,hh,hk.1,hk.2.2]
  · have z : (K : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hkm
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 he
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    unfold A B C D
    push_cast at e ⊢
    rw [z]
    linear_combination 10*e

end FifthPairs

namespace FifthPairs
open FifthPairs.GapData

private theorem boundN (p q n g : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (eg : g=4*p*q-n) (hg : 0 < g)
    (hl : g*n < 5*(p^2+q^2)) :
    7*p*q ≤ 2*n ∧ g*p ≤ 3*q ∧ 10*g ≤ n ∧ 32 ≤ n := by
  have pq := mul_le_mul_of_nonneg_left hq (show 0 ≤ p by omega)
  have hq' : 0 < q := by omega
  have hn' : 11 ≤ n := by omega
  have h1 : g < 5*q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ n by omega)
    nlinarith only [hl,pq,mul_le_mul_of_nonneg_right hn hq'.le,hq']
  have h2 : 7*q ≤ n := by nlinarith only [eg,h1,mul_le_mul_of_nonneg_right hp hq'.le]
  have h3 : 7*g < 10*q := by
    apply lt_of_mul_lt_mul_right _ hq'.le
    nlinarith only [hl,pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,
      mul_le_mul_of_nonneg_right h2 hg.le]
  have h4 : 7*p*q ≤ 2*n := by
    nlinarith only [h3,eg,mul_le_mul_of_nonneg_right hp hq'.le,hq']
  have h5 : g*p ≤ 3*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [mul_le_mul_of_nonneg_right h4 hg.le,hl,
      pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,sq_nonneg q]
  have h6 : g ≤ q := by nlinarith only [h5,mul_le_mul_of_nonneg_right hp hg.le]
  have h7 : 21*q ≤ 2*n := by
    nlinarith only [h4,mul_le_mul_of_nonneg_right hp hq'.le]
  exact ⟨h4,h5,by omega,by omega⟩


theorem lower_gn (p q n g S : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (_hn : p+q+5 ≤ n) (eg : g=4*p*q-n) (es : S=p^2+q^2) (he : R p q n = 0)
    (h4 : 7*p*q ≤ 2*n) : 3*S < g*n := by
  have h := main_relation p q n g S he eg es
  have hs : 18 ≤ S := by nlinarith [sq_nonneg (p-3),sq_nonneg (q-3)]
  have hn' : 10*q ≤ n := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q by omega)]
  have hns : 50*S ≤ n^2 := by
    nlinarith only [es,pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,
      pow_le_pow_left₀ (show 0 ≤ 10*q by omega) hn' 2]
  by_contra! hle
  nlinarith only [h,hle,mul_le_mul_of_nonneg_right hle (sq_nonneg n),
    mul_le_mul_of_nonneg_left hle (show 0 ≤ S by omega),
    mul_le_mul_of_nonneg_left hns (show 0 ≤ S by omega),
    mul_le_mul_of_nonneg_right hs (sq_nonneg n),hs,hns,sq_nonneg g,sq_nonneg S]

set_option maxHeartbeats 1300000 in
theorem gap_filters (a b c d : ℤ) (hd : 1 ≤ d) (hab : b < a) (hbc : c ≤ b)
    (hl : a+d+1=b+c) (he : a^5+d^5+1=b^5+c^5) :
    (∀ m : ℤ, adj (a-b)*adj (a-c) ≠ m^2) ∧
    (∀ m : ℤ, adj (a-c)*adj (a+d) ≠ m^2) := by
  let p := 2*(a-b)+1
  let q := 2*(a-c)+1
  let n := 2*(b+c)-1
  let g := 4*p*q-n
  have hp : 3 ≤ p := by unfold p; omega
  have hq : p ≤ q := by unfold p q; omega
  have hn : p+q+5 ≤ n := by unfold p q n; omega
  have hr : R p q n = 0 := transform a b c d hl he
  obtain ⟨hg,hgn,_⟩ := basic_bounds p q n g _ hp hq hn rfl rfl hr
  obtain ⟨h4,h5,_,_⟩ := boundN p q n g hp hq hn rfl hg hgn
  have hi := lower_gn p q n g _ hp hq hn rfl rfl hr h4
  have hq' : 3 ≤ q := by omega
  have he1 : 4*adj (a-b) = p^2-1 := by unfold adj p; ring
  have he2 : 4*adj (a-c) = q^2-1 := by unfold adj q; ring
  have he3 : 4*adj (a+d) = n^2-1 := by unfold adj n; rw [← hl]; ring
  constructor
  · intro m hm
    have hs := gap_square a b c d hl he
    rw [hm,← sq_abs m] at hs
    have hh : 16*m^2=(p^2-1)*(q^2-1) := by rw [← hm,← he1,← he2]; ring
    have h1 : 2 ≤ |m| := by
      by_contra! hh'
      have hu := pow_le_pow_left₀ (abs_nonneg m) (show |m| ≤ 1 by omega) 2
      have hb : 8*8 ≤ (p^2-1)*(q^2-1) := by
        apply mul_le_mul (by nlinarith) (by nlinarith) (by decide) (by nlinarith)
      nlinarith only [hh,hb,hu,sq_abs m]
    have h2 : |m| < 2*n := by
      have lt : |m| < p*q := by
        by_contra! hh'
        have le := pow_le_pow_left₀ (show 0 ≤ p*q by positivity) hh' 2
        nlinarith only [hh,le,sq_abs m,sq_nonneg (p*q),sq_nonneg q,
          show 9 ≤ p^2 by nlinarith only [hp]]
      linarith only [h4,lt,hn,hq,hp]
    exact no_square_aux _ n _ h1 h2 hs
  · intro m hm
    have hh : (4*m)^2=(q^2-1)*(n^2-1) := by rw [← he2,← he3]; linear_combination -16*hm
    have hgq : g ≤ q := by nlinarith only [h5,mul_le_mul_of_nonneg_right hp hg.le]
    have hgdef : g=4*p*q-n := rfl
    apply between (x := 4*m) (k := q*n-2*p)
    · nlinarith only [hh,hi,congrArg (fun t => t*n) hgdef,
        pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,sq_nonneg q]
    · nlinarith only [hh,congrArg (fun t => t*n) hgdef,
        mul_le_mul_of_nonneg_right hgq (show 0 ≤ n by omega),
        mul_pos (show 0 < q by omega) (show 0 < n by omega),sq_nonneg q,
        show 4*p ≤ 4*p^2 by nlinarith only [hp]]

theorem example_family (d : ℤ) (hd : 1 ≤ d) :
    (-(d+51))^5+(d+50)^5+(d+2)^5+(-d)^5 ≠ 1 := by
  intro h
  have e := (gap_filters (d+51) (d+50) (d+2) d hd (by omega) (by omega)
    (by omega) (by linarith)).1 70
  apply e
  unfold adj
  ring

end FifthPairs

namespace FifthPairs

private theorem convex (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x^5+y^5 ≤ (x+y-1)^5+1 := by
  obtain ⟨u,hu⟩ := Int.le.dest hx
  obtain ⟨v,hv⟩ := Int.le.dest hy
  rw [← hu,← hv,← sub_nonneg]
  ring_nf
  positivity

private theorem triple (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x^5+y^5+z^5 < (x+y+z-1)^5+1 ∧
    x^5+y^5+z^5+1 < (x+y+z+1)^5 := by
  have h1 := convex x y hx hy
  have h2 := convex (x+y-1) z (by omega) hz
  have hgap (t : ℤ) (ht : 1 ≤ t) : t^5 + 3 < (t+1)^5 := by
    have h : 1 ≤ t^4 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) ht 4
    linarith only [h,ht,show 0 ≤ t^3 by positivity,sq_nonneg t]
  have h3 := hgap (x+y-1+z-1) (by omega)
  have h4 := pow_le_pow_left₀ (show 0 ≤ x+y+z-1 by omega)
      (show x+y+z-1 ≤ x+y+z+1 by omega) 5
  constructor <;> linarith only [h1,h2,h3,h4]

private theorem impossible (x y z t : ℤ) (hs : x+y+z+t=1) (hf : x^5+y^5+z^5+t^5=1)
    (h : (0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0)) : False := by
  rcases h with hp|hn
  · have he := (triple x y z (by omega) (by omega) (by omega)).1
    rw [show x+y+z-1= -t by omega] at he
    linarith
  · have he := (triple (-x) (-y) (-z) (by omega) (by omega) (by omega)).2
    rw [show -x + -y + -z + 1=t by omega] at he
    linarith

set_option maxHeartbeats 800000 in
theorem sign (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) : 0 < a*b*c*d := by
  simp only [ne_eq,mul_eq_zero,not_or] at hne
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hne
  have h1 := impossible a b c d hs hf
  have h2 := impossible a b d c (by omega) (by linarith)
  have h3 := impossible a c d b (by omega) (by linarith)
  have h4 := impossible b c d a (by omega) (by linarith)
  rcases lt_or_gt_of_ne ha with a1|a1 <;> rcases lt_or_gt_of_ne hb with b1|b1 <;>
    rcases lt_or_gt_of_ne hc with c1|c1 <;> rcases lt_or_gt_of_ne hd with d1|d1 <;>
    first | (exfalso; apply h1; omega) | (exfalso; apply h2; omega) |
      (exfalso; apply h3; omega) | (exfalso; apply h4; omega) |
      (simp only [mul_pos_iff,mul_neg_iff]; omega)

theorem balanced (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    360 ∣ cubic a b c d ∧ 360 ∣ a*b*c*d ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ cubic a b c d+1 → 3 ∣ p-1 :=
  package a b c d hs hf (sign a b c d hs hf hne)

theorem no_two_zero (a b c d : ℤ) (hs : a+b+c+d=1)
    (hne : a*b*c*d ≠ 0) (ha : 3 ∣ a) (hb : 3 ∣ b)
    (hc : 3 ∣ c+1) (hd : 3 ∣ d+1) : a^5+b^5+c^5+d^5 ≠ 1 := by
  intro hf
  exact excluded_class a b c d hs (sign a b c d hs hf hne) ha hb hc hd hf

theorem square_not_sufficient :
    pairs (-19) 18 17 (-15) ≠ 0 ∧
    5*(239:ℤ)^2+20*pairs (-19) 18 17 (-15)=5 ∧
    (-19:ℤ)^5+18^5+17^5+(-15)^5=73951 := by decide +kernel

end FifthPairs

#print axioms FifthPairs.square_id
#print axioms FifthPairs.square_product_bound
#print axioms FifthPairs.square_not_sufficient
#print axioms FifthPairs.gap_filters
#print axioms FifthPairs.example_family
#print axioms FifthPairs.balanced
#print axioms FifthPairs.no_two_zero
#print axioms FifthPairs.lift_family
