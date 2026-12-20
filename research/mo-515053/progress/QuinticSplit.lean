import Mathlib

/-!
# Factor restrictions on four nonzero signed fifth powers summing to one

The argument includes the needed local gap and prime lemmas.
The new results are in FifthSplit. No existence or nonexistence conclusion
is claimed for the unrestricted problem.

* forced_split and v63 concern the branch where the linear sum is one.
* discriminant, avoid, sample, pair_sum_coprime and inert_prime are unrestricted.
-/

/-!
The balanced linear sum case for four signed fifth powers.
The principal goal here is to force a quadratic disparity of the gaps.
-/
namespace BalancedGaps

def R (p q n : ℤ) : ℤ :=
  let P := p*q
  let S := p^2+q^2
  (-4)*P^2+4*P*S*n+4*P*n^3+12*P*n-S^2-6*S*n^2-2*S-n^4-2*n^2+51

def Delta (p q n : ℤ) : ℤ :=
  let g := 4*p*q-n
  500*(p^2+q^2)-100*g*n-16*g^2-75

theorem transform (a b c d : ℤ) (hl : a+d+1=b+c)
    (he : a^5+d^5+1=b^5+c^5) :
    R (2*(a-b)+1) (2*(a-c)+1) (2*(b+c)-1) = 0 := by
  have hd : d=b+c-a-1 := by omega
  subst d
  unfold R
  dsimp only
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination 256 * he

def residueCheck (p q n : ZMod 9) : Prop :=
  let P := p*q
  let S := p^2+q^2
  let g := 4*p*q-n
  (-4*P^2+4*P*S*n+4*P*n^3+12*P*n-S^2-6*S*n^2-2*S-n^4-2*n^2+51 = 0) →
  let D := 500*S-100*g*n-16*g^2-75
  D ≠ 1 ∧ D ≠ 129

private theorem modNine (p q n : ℤ) (he : R p q n = 0) :
    Delta p q n ≠ 1 ∧ Delta p q n ≠ 129 := by
  have tab : ∀ a b c : ZMod 9, residueCheck a b c := by
    unfold residueCheck
    decide +kernel
  have he' := congrArg (fun z : ℤ => (z : ZMod 9)) he
  unfold R at he'
  dsimp only at he'
  push_cast at he'
  have test := tab p q n he'
  constructor
  · intro e
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) e
    unfold Delta at hh
    dsimp only at hh
    push_cast at hh
    exact test.1 hh
  · intro e
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) e
    unfold Delta at hh
    dsimp only at hh
    push_cast at hh
    exact test.2 hh

private theorem modTwentyFive (p q n : ℤ) :
    Delta p q n ≠ 33 ∧ Delta p q n ≠ 65 ∧ Delta p q n ≠ 97 := by
  have tab : ∀ z : ZMod 25, -16*z^2 ≠ 33 ∧ -16*z^2 ≠ 65 ∧ -16*z^2 ≠ 97 := by decide +kernel
  let g := 4*p*q-n
  have hh : Delta p q n = 25*(20*(p^2+q^2)-4*g*n-3)+(-16*g^2) := by unfold Delta g; ring
  have hmod : ((Delta p q n : ℤ) : ZMod 25) = -16*(g : ZMod 25)^2 := by
    rw [hh]
    push_cast
    rw [show (25 : ZMod 25)=0 by decide]
    ring
  have test := tab g
  refine ⟨?_,?_,?_⟩
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.1 hmod.symm
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.2.1 hmod.symm
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.2.2 hmod.symm

private theorem odd_sq (z : ℤ) (hz : z%2=1) : z^2%8=1 := by
  have hh : z^2 % 8 = (z%8)^2 % 8 :=
    Int.ModEq.pow 2 (show z ≡ z%8 [ZMOD 8] from (Int.emod_emod z 8).symm)
  rw [hh]
  have hi : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases hi with h|h|h|h <;> rw [h] <;> norm_num

theorem delta_lower (p q n : ℤ) (hp : p%2=1) (hq : q%2=1) (hn : n%2=1)
    (he : R p q n = 0) (hpos : 0 < Delta p q n) : 161 ≤ Delta p q n := by
  have hg : (4*p*q-n)%2=1 := by rw [mul_assoc]; omega
  have h1 := odd_sq p hp
  have h2 := odd_sq q hq
  have h3 := odd_sq n hn
  have h4 := odd_sq _ hg
  have h5 : p*q*n%2=1 := by rw [Int.mul_emod,Int.mul_emod p q,hp,hq,hn]; norm_num
  have h6 : Delta p q n % 32 = 1 := by
    have e : Delta p q n = 500*(p^2+q^2)-400*(p*q*n)+100*n^2-16*(4*p*q-n)^2-75 := by
      unfold Delta; ring
    rw [e]
    omega
  obtain ⟨a,b⟩ := modNine p q n he
  obtain ⟨c,d,e⟩ := modTwentyFive p q n
  omega

end BalancedGaps

namespace BalancedGaps

def K (n g S : ℤ) := (50*n-4*g)^2 + 500*S +1075
def E (n g : ℤ) := 4800*g^3*n - 256*g^4 + 547500*g*n - 80900*g^2 + 12669375

theorem certificate (p q n : ℤ) (he : R p q n = 0) :
    Delta p q n * K n (4*p*q-n) (p^2+q^2) = E n (4*p*q-n) := by
  unfold R at he
  unfold Delta K E
  dsimp only at he ⊢
  linear_combination -250000 * he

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

theorem positive (p q n g S : ℤ) (_hn : 11 ≤ n) (hg : 0 < g) (hgs : g < 5*n)
    (es : 18 ≤ S) (hE : Delta p q n * K n g S = E n g) :
    0 < Delta p q n := by
  have h1 : 0 < g^3*(4800*n-256*g) := mul_pos (by positivity) (by omega)
  have h2 : 0 < g*(547500*n-80900*g) := mul_pos hg (by omega)
  have h3 : 0 < E n g := by unfold E; linarith only [h1,h2]
  have hk : 0 < K n g S := by unfold K; positivity
  exact pos_of_mul_pos_left (hE.symm ▸ h3 : 0 < Delta p q n * K n g S) hk.le

end BalancedGaps

namespace BalancedGaps

private theorem bootstrap (p q n g : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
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

private theorem extreme (p q n g : ℤ) (hp : 3 ≤ p) (hq : 5*p ≤ q)
    (eg : g=4*p*q-n) (hg : 0 < g) (hl : g*n < 5*(p^2+q^2))
    (h4 : 7*p*q ≤ 2*n) (hs : q ≤ 10*p^2) :
    24*g ≤ n ∧ g^3 ≤ 73*n := by
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have hr : (5*p)^2 ≤ q^2 := pow_le_pow_left₀ (by omega) hq 2
  have h1 : 2*g*p ≤ 3*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hl,hr,mul_le_mul_of_nonneg_right h4 hg.le,sq_nonneg q]
  have h2 : 2*g ≤ q := by nlinarith only [h1,mul_le_mul_of_nonneg_right hp hg.le]
  have h3 : 19*p*q ≤ 5*n := by
    nlinarith only [eg,h2,mul_le_mul_of_nonneg_right hp hq'.le,hq']
  have h5 : 5*g*p ≤ 7*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hl,hr,mul_le_mul_of_nonneg_right h3 hg.le,sq_nonneg q]
  have h6 : 15*g ≤ 7*q := by nlinarith only [h5,mul_le_mul_of_nonneg_right hp hg.le]
  have h7 : 57*q ≤ 5*n := by
    nlinarith only [h3,mul_le_mul_of_nonneg_right hp hq'.le]
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
  have cub := pow_le_pow_left₀ (show 0 ≤ 5*g*p by positivity) h5 3
  have range := pow_le_pow_left₀ hq'.le hs 2
  have scale := mul_le_mul_of_nonneg_right h3 (show 0 ≤ p^3 by positivity)
  linarith only [cub,scale,mul_le_mul_of_nonneg_right range hq'.le,
    show 0 ≤ q*p^4 by positivity]

theorem quadratic_gap (p q n : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (op : p%2=1) (oq : q%2=1) (on' : n%2=1)
    (he : R p q n = 0) : 10*p^2 < q := by
  let g := 4*p*q-n
  let S := p^2+q^2
  have hs : 18 ≤ S := by unfold S; nlinarith [sq_nonneg (p-3),sq_nonneg (q-3)]
  obtain ⟨hg,hl,hgs⟩ := basic_bounds p q n g S hp hq hn rfl rfl he
  obtain ⟨h4,h5,h6,h7⟩ := bootstrap p q n g hp hq hn rfl hg hl
  have hE : Delta p q n * K n g S = E n g := certificate p q n he
  have hpos := positive p q n g S (by omega) hg hgs hs hE
  have hD := delta_lower p q n op oq on' he hpos
  have hK : 2401*n^2 ≤ K n g S := by
    have hh : 49*n ≤ 50*n-4*g := by omega
    unfold K
    nlinarith only [hs,pow_le_pow_left₀ (show 0 ≤ 49*n by omega) hh 2]
  have low : 386561*n^2 ≤ E n g := by
    rw [← hE]
    have := mul_le_mul hD hK (by positivity) (by omega)
    linarith only [this]
  by_contra! small
  have hn2 : 1024 ≤ n^2 := by nlinarith
  have high : 4800*g^3+547500*g ≤ 374000*n := by
    by_cases hq5 : 5*p ≤ q
    · obtain ⟨h8,h9⟩ := extreme p q n g hp hq5 rfl hg hl h4 small
      linarith only [h8,h9,h7]
    · have h8 : g ≤ 15 := by
        apply le_of_mul_le_mul_right _ (show 0 < p by omega)
        linarith only [h5,hq5]
      have h9 := pow_le_pow_left₀ hg.le h8 2
      linarith only [mul_le_mul_of_nonneg_right h9 hg.le,h6,h7]
  unfold E at low
  linarith only [low,hn2,mul_le_mul_of_nonneg_right high (show 0 ≤ n by omega),
    sq_nonneg g,show 0 ≤ g^4 by positivity]

end BalancedGaps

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
open BalancedGaps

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

end FifthPairs

namespace FifthSplit
open BalancedGaps FifthPairs
theorem scaled_g (p q n g S : ℤ) (hp : 3 ≤ p) (hq : 10*p^2 < q)
    (eg : g=4*p*q-n) (es : S=p^2+q^2) (hg : 0 < g)
    (lo : 3*S < g*n) (hi : g*n < 5*S) (hn : 7*p*q ≤ 2*n) :
    7*p < g ∧ 3*g*p ≤ 4*q := by
  have hpq : 30*p ≤ q := by nlinarith only [hp,hq,mul_le_mul_of_nonneg_right hp (show 0 ≤ p by omega)]
  have hq0 : 0 < q := by omega
  have hs : 900*S ≤ 901*q^2 := by
    nlinarith only [es,pow_le_pow_left₀ (show 0 ≤ 30*p by omega) hpq 2]
  have h1 : 7*p < g := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p*q by positivity)
    have h2 := mul_lt_mul_of_pos_right hq hq0
    nlinarith only [lo,es,h2,congrArg (fun z => g*z) eg,sq_nonneg g,sq_nonneg p,sq_nonneg q]
  have h2 : 2*g*p ≤ 3*q := by
    apply le_of_mul_le_mul_right _ hq0
    nlinarith only [mul_le_mul_of_nonneg_left hn hg.le,hi,hs,sq_nonneg q]
  have h3 : 2*g ≤ q := by nlinarith only [h2,mul_le_mul_of_nonneg_right hp hg.le]
  have h4 : 23*p*q ≤ 6*n := by
    nlinarith only [eg,h3,mul_le_mul_of_nonneg_right hp hq0.le]
  refine ⟨h1,?_⟩
  apply le_of_mul_le_mul_right _ hq0
  nlinarith only [mul_le_mul_of_nonneg_left h4 hg.le,hi,hs,sq_nonneg q]

theorem error_g (p q n g S : ℤ) (hr : R p q n=0) (eg : g=4*p*q-n)
    (es : S=p^2+q^2) (hg : 0 < g) (lo : 3*S < g*n) (hi : g*n < 5*S)
    (hc : 10*g ≤ n) (hn : 32 ≤ n) :
    4*g^2 ≤ 25*(5*S-g*n) ∧ 4*(5*S-g*n) ≤ g^2+8 := by
  have eq := main_relation p q n g S hr eg es
  have hs : 0 ≤ S := by nlinarith only [es,sq_nonneg p,sq_nonneg q]
  have h1 := mul_nonneg (show 0 ≤ 5*S-g*n by omega) (show 0 ≤ 4*(g*n)-5*S by omega)
  have h2 := pow_le_pow_left₀ (show 0 ≤ 10*g by omega) hc 2
  have h3 := mul_le_mul_of_nonneg_right hc (show 0 ≤ n by omega)
  have h4 : 1024 ≤ n^2 := by nlinarith
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
    nlinarith only [eq,h1,h2,h4,lo,hs,sq_nonneg g]
  · apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
    nlinarith only [eq,sq_nonneg (g*n-2*S),h3,h4,hs,sq_nonneg g]

theorem small_error (p q n g S E V : ℤ) (hp : 3 ≤ p)
    (hg : 7*p < g) (hgq : 3*g*p ≤ 4*q) (ev : 4*V=q^2-1)
    (ee : 4*E = g^2-3*(5*S-g*n)-3*p^2+23)
    (lo : 4*g^2 ≤ 25*(5*S-g*n)) (hi : 4*(5*S-g*n) ≤ g^2+8) :
    8 < E ∧ p^2*E < V := by
  have hp2 : 9 ≤ p^2 := by nlinarith
  have h1 := pow_le_pow_left₀ (show 0 ≤ 7*p by omega) hg.le 2
  have h2 : 100*E + 100 ≤ 13*g^2 := by linarith only [lo,ee,hp2]
  have h : 0 < g := by omega
  have h3 := pow_le_pow_left₀ (show 0 ≤ 3*g*p by positivity) hgq 2
  exact ⟨by linarith only [h1,hi,ee,hp2],by
    nlinarith only [h3,ev,mul_le_mul_of_nonneg_right h2 (sq_nonneg p),hp2,sq_nonneg q]⟩

end FifthSplit

namespace FifthSplit
open FifthPairs BalancedGaps

def LargeSplit (V p C : ℤ) : Prop :=
  ∃ x y : ℤ, V=x*y ∧ IsCoprime x y ∧ p^2 < x ∧ p^2 < y ∧ x ∣ C ∧ y ∣ C+1 ∧
    ∀ r : ℕ, r.Prime → (r : ℤ) ∣ y → 3 ∣ r-1

theorem split_of_residual (p V C E T : ℤ)
    (hV : 0 < V) (hdiv : V ∣ C*(C+1)) (eid : E=T*V-8*C)
    (he : 8 < E) (hb : p^2*E < V)
    (hpr : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ C+1 → 3 ∣ r-1) :
    LargeSplit V p C := by
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have xdv := (abs_dvd x C).mpr hx
  have ydv := (abs_dvd y (C+1)).mpr hy
  have eq : V = |x| * |y| := by rw [← abs_mul,← hxy,abs_of_pos hV]
  have hcp : IsCoprime C (C+1) := ⟨-1,1,by ring⟩
  have hxe : |x| ∣ E := by
    rw [eid,eq]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right xdv _)
  have hye : |y| ∣ E-8 := by
    rw [eid,eq,show T*(|x| * |y|)-8*C-8=T*(|x| * |y|)-8*(C+1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right ydv _)
  have hxl := Int.le_of_dvd (show 0 < E by omega) hxe
  have hyl := Int.le_of_dvd (show 0 < E-8 by omega) hye
  refine ⟨|x|,|y|,eq,
    (hcp.of_isCoprime_of_dvd_left xdv).of_isCoprime_of_dvd_right ydv,
    ?_,?_,xdv,ydv,fun r hr h => hpr r hr (dvd_trans h ydv)⟩
  · by_contra! hn
    have h := mul_le_mul hn (show |y| ≤ E by omega) (abs_nonneg y) (sq_nonneg p)
    linarith only [h,eq,hb]
  · by_contra! hn
    have h := mul_le_mul hn hxl (abs_nonneg x) (sq_nonneg p)
    linarith only [h,eq,hb]

set_option maxHeartbeats 1000000 in
theorem forced_split (a b c d : ℤ) (hd : 1 ≤ d) (hab : b < a) (hbc : c ≤ b)
    (hl : a+d+1=b+c) (hf : a^5+d^5+1=b^5+c^5) :
    LargeSplit (adj (a-c)) (2*(a-b)+1) (cubic (-a) b c (-d)) := by
  let p := 2*(a-b)+1
  let q := 2*(a-c)+1
  let n := 2*(b+c)-1
  let g := 4*p*q-n
  let S := p^2+q^2
  let V := adj (a-c)
  let C := cubic (-a) b c (-d)
  let E := (64*adj (a-b)+3)*V-8*C
  have hp : 3 ≤ p := by unfold p; omega
  have hq : p ≤ q := by unfold p q; omega
  have hn : p+q+5 ≤ n := by unfold p q n; omega
  have hr : R p q n = 0 := transform a b c d hl hf
  have hx := quadratic_gap p q n hp hq hn (by unfold p; omega) (by unfold q; omega)
    (by unfold n; omega) hr
  obtain ⟨hg,hgn,_⟩ := basic_bounds p q n g S hp hq hn rfl rfl hr
  obtain ⟨h4,_,h10,h32⟩ := BalancedGaps.bootstrap p q n g hp hq hn rfl hg hgn
  have hi := lower_gn p q n g S hp hq hn rfl rfl hr h4
  have hs := scaled_g p q n g S hp hx rfl rfl hg hi hgn h4
  have ht := error_g p q n g S hr rfl rfl hg hi hgn h10 h32
  have hev : 4*V=q^2-1 := by unfold V adj q; ring
  have he : 4*E=g^2-3*(5*S-g*n)-3*p^2+23 := by
    unfold E V C g S p q n adj cubic elem2
    rw [show d=b+c-a-1 by omega]
    ring
  obtain ⟨he1,he2⟩ := small_error p q n g S E V hp hs.1 hs.2 hev he ht.1 ht.2
  have hV : 0 < V := by
    unfold V adj
    have h : 0 < a-c := by omega
    positivity
  have hdv : V ∣ C*(C+1) := by
    have eq := gap_square a b c d hl hf
    refine ⟨adj (a-b)*adj (a+d),?_⟩
    have hw : (2*(b+c)-1)^2-1=4*adj (a+d) := by rw [← hl]; unfold adj; ring
    rw [hw] at eq
    unfold C V
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination eq
  have hprod : 0 < (-a)*b*c*(-d) := by
    rw [show (-a)*b*c*(-d)=a*b*c*d by ring]
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    positivity
  have hpr := (FifthPairs.package (-a) b c (-d) (by omega) (by linarith only [hf]) hprod).2.2
  exact split_of_residual p V C E (64*adj (a-b)+3) hV hdv rfl he1 he2 hpr

end FifthSplit

namespace FifthSplit
open FifthPairs

theorem v63 (d : ℤ) (hd : 1 ≤ d) :
    (-(d+65))^5+(d+64)^5+(d+2)^5+(-d)^5 ≠ 1 := by
  intro hf
  obtain ⟨x,y,he,_,_,hy,_,_,hr⟩ := forced_split (d+65) (d+64) (d+2) d hd
    (by omega) (by omega) (by omega) (by linarith only [hf])
  rw [show d+65-(d+64)=1 by ring] at hy
  rw [show d+65-(d+2)=63 by ring] at he
  have h2 : ¬ (2:ℤ) ∣ y := fun e => (by decide : ¬ 3 ∣ (2:ℕ)-1) (hr 2 (by decide) e)
  have h3 : ¬ (3:ℤ) ∣ y := fun e => (by decide : ¬ 3 ∣ (3:ℕ)-1) (hr 3 (by decide) e)
  have p2 : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have p3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have cp2 := p2.coprime_iff_not_dvd.mpr h2
  have cp3 := p3.coprime_iff_not_dvd.mpr h3
  have hc : IsCoprime ((2:ℤ)^6*3^2) y := cp2.pow_left.mul_left cp3.pow_left
  have h7 : y ∣ 7 := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [show (2:ℤ)^6*3^2*7=adj 63 by decide,he]
    exact dvd_mul_left _ _
  have hm := Int.le_of_dvd (by decide : (0:ℤ) < 7) h7
  norm_num at hy
  omega

end FifthSplit

namespace FifthSplit
open FifthPairs

/-- The unknown offset obeys three simultaneous factorizations. -/
theorem offset_identities (a b c d u v w : ℤ) (hl : a+d+1=b+c)
    (hu : u=a-b) (hv : v=a-c) (hw : w=a+d) :
    let C := cubic (-a) b c (-d)
    adj (d-u*v) = C + adj u * adj v ∧
    adj (d+u*(w+1)) = C + adj u * adj w ∧
    adj (d+v*(w+1)) = C + adj v * adj w := by
  subst u v w
  dsimp only
  rw [show a=b+c-d-1 by omega]
  unfold adj cubic elem2
  exact ⟨by ring,by ring,by ring⟩

theorem offset_split (a b c d : ℤ) (hd : 1 ≤ d) (hab : b < a) (hbc : c ≤ b)
    (hl : a+d+1=b+c) (hf : a^5+d^5+1=b^5+c^5) :
    LargeSplit (adj (a-c)) (2*(a-b)+1) (adj (d-(a-b)*(a-c))) := by
  obtain ⟨x,y,eq,hcp,hx,hy,hcx,hcy,hpr⟩ := forced_split a b c d hd hab hbc hl hf
  have off := (offset_identities a b c d _ _ _ hl rfl rfl rfl).1
  refine ⟨x,y,eq,hcp,hx,hy,?_,?_,hpr⟩
  · rw [off,eq]
    exact dvd_add hcx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · rw [off,eq,add_right_comm]
    exact dvd_add hcy (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

end FifthSplit

namespace FifthSplit
open FifthPairs

/-- A necessary square modulo the entire product of all six pair sums. -/
theorem discriminant (a b c d s : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) :
    ∃ z : ℤ, z^2 - 5*s*(s^5+4) = -100*pairs a b c d := by
  refine ⟨5*(2*cubic a b c d+s^3),?_⟩
  linear_combination 5 * square_id a b c d s hs hf

theorem avoid (a b c d s : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) (m : ℕ)
    (bad : ∀ z : ZMod m, z^2 ≠ 5*(s : ZMod m)*((s : ZMod m)^5+4)) :
    ¬ (m : ℤ) ∣ pairs a b c d := by
  intro hd
  obtain ⟨z,hz⟩ := discriminant a b c d s hs hf
  have he := congrArg (fun t : ℤ => (t : ZMod m)) hz
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast at he
  rw [hm,mul_zero] at he
  exact bad z (sub_eq_zero.mp he)

theorem sample (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1) :
    (a+b+c+d= -29 → ¬ (7:ℤ) ∣ pairs a b c d) ∧
    (a+b+c+d=31 → ¬ (29:ℤ) ∣ pairs a b c d) := by
  exact ⟨fun hs => avoid a b c d (-29) hs.symm hf 7 (by decide +kernel),
    fun hs => avoid a b c d 31 hs.symm hf 29 (by decide +kernel)⟩

theorem pair_sum_coprime (a b c d : ℤ) (hf : a^5+b^5+c^5+d^5=1) :
    IsCoprime (a+b) (c+d) := by
  refine ⟨a^4-a^3*b+a^2*b^2-a*b^3+b^4,c^4-c^3*d+c^2*d^2-c*d^3+d^4,?_⟩
  linear_combination hf

set_option maxHeartbeats 1500000 in
theorem pair_remainder (a b c d s r : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) (hr : 5*r=s^5-1) :
    (a+b) ∣ r-c*d*(c+d)*(c^2+c*d+d^2) := by
  subst s
  refine ⟨a*b*(a^2+a*b+b^2)+(c+d)*((a+b)^3+2*(a+b)^2*(c+d)+2*(a+b)*(c+d)^2+(c+d)^3),?_⟩
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination hr+hf

theorem inert_prime (a b c d s r : ℤ) (hs : s=a+b+c+d)
    (hf : a^5+b^5+c^5+d^5=1) (hr : 5*r=s^5-1)
    (p : ℕ) (hp : p.Prime) (hne : p ≠ 3) (hbad : ¬ 3 ∣ p-1)
    (hab : (p:ℤ) ∣ a+b) (hpr : (p:ℤ) ∣ r) : (p:ℤ) ∣ c*d := by
  have hd := dvd_trans hab (pair_remainder a b c d s r hs hf hr)
  have hx : (p:ℤ) ∣ c*d*(c+d)*(c^2+c*d+d^2) := by
    simpa using dvd_sub hpr hd
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn : ¬ (p:ℤ) ∣ c+d := by
    intro ht
    obtain ⟨u,v,h⟩ := pair_sum_coprime a b c d hf
    exact hp'.not_isUnit (isUnit_of_dvd_one (h ▸ dvd_add (dvd_mul_of_dvd_right hab u) (dvd_mul_of_dvd_right ht v)))
  rcases hp'.dvd_mul.mp hx with h|h
  · exact (hp'.dvd_mul.mp h).resolve_right hn
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  let x : ZMod p := c
  let y : ZMod p := d
  change x^2+x*y+y^2=0 at hz
  by_cases hy : y=0
  · exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hy) _
  have hpow : (x/y)^3=1 := by
    have e : x^3=y^3 := by linear_combination (x-y)*hz
    rw [div_pow,e,div_self (pow_ne_zero _ hy)]
  have hxy : x/y ≠ 0 := fun e => by simp [e] at hpow
  have hc : Nat.Coprime 3 (p-1) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hbad
  obtain ⟨i,hi⟩ := exists_pow_eq_self_of_coprime
    (hc.of_dvd_right (ZMod.orderOf_dvd_card_sub_one hxy))
  rw [hpow,one_pow] at hi
  have e := (div_eq_one_iff_eq hy).mp hi.symm
  rw [e] at hz
  have H : (3:ZMod p)*y^2=0 := by linear_combination hz
  have h3 := (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ hy)
  have dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
  exact (hne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp dvd)).elim

end FifthSplit

#print axioms FifthSplit.forced_split
#print axioms FifthSplit.offset_identities
#print axioms FifthSplit.offset_split
#print axioms FifthSplit.v63
#print axioms FifthSplit.discriminant
#print axioms FifthSplit.avoid
#print axioms FifthSplit.sample
#print axioms FifthSplit.pair_sum_coprime
#print axioms FifthSplit.pair_remainder
#print axioms FifthSplit.inert_prime
