import Mathlib

/-!
# Four nonzero signed fifth powers summing to one

GlobalCubic.original_bound gives a global cubic restriction with explicit
dependence on the absolute linear sum. ThreeTerms.negative_product treats
the one-against-three sign pattern, with no upper bound on the bases.

Included prerequisite normalization and quadratic estimates are from the
previous local work. The original existence question remains open here.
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

/-! Four-coordinate descent, absolute gaps and lower power moments. -/
namespace FifthMoments

def m (a b c d e : ℤ) (k : ℕ) := a^k - b^k - c^k + e*d^k

private theorem step1 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 2 ≤ 0) : m a b c d e 1 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^1 ≤ c^1 := by gcongr
  have left : 1 ≤ 1*b^0*(a-b)^2 := by
    have h1 : (1:ℤ)^0 ≤ b^0 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have right : 0 ≤ 1*d^0*(c-d)^2 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^1 * (2*b-1*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,right,offset,plus]

private theorem step2 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 3 ≤ 0) : m a b c d e 2 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^2 ≤ c^2 := by gcongr
  have left : 3 ≤ 3*b^1*(a-b)^2 := by
    have h1 : (1:ℤ)^1 ≤ b^1 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 2*b^0*(a-b)^3 := by positivity
  have right : 0 ≤ 3*d^1*(c-d)^2 + 1*d^0*(c-d)^3 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^2 * (3*b-2*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

private theorem step3 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 4 ≤ 0) : m a b c d e 3 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^3 ≤ c^3 := by gcongr
  have left : 6 ≤ 6*b^2*(a-b)^2 := by
    have h1 : (1:ℤ)^2 ≤ b^2 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 8*b^1*(a-b)^3 + 3*b^0*(a-b)^4 := by positivity
  have right : 0 ≤ 6*d^2*(c-d)^2 + 4*d^1*(c-d)^3 + 1*d^0*(c-d)^4 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^3 * (4*b-3*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

private theorem step4 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 5 ≤ 1) : m a b c d e 4 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^4 ≤ c^4 := by gcongr
  have left : 10 ≤ 10*b^3*(a-b)^2 := by
    have h1 : (1:ℤ)^3 ≤ b^3 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 20*b^2*(a-b)^3 + 15*b^1*(a-b)^4 + 4*b^0*(a-b)^5 := by positivity
  have right : 0 ≤ 10*d^3*(c-d)^2 + 10*d^2*(c-d)^3 + 5*d^1*(c-d)^4 + 1*d^0*(c-d)^5 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^4 * (5*b-4*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

theorem lower_moments {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) :
    m a b c d e 1 < 0 ∧ m a b c d e 2 < 0 ∧
    m a b c d e 3 < 0 ∧ m a b c d e 4 < 0 := by
  have h4 := step4 hab hbc hcd hd he h
  have h3 := step3 hab hbc hcd hd he h4.le
  have h2 := step2 hab hbc hcd hd he h3.le
  exact ⟨step1 hab hbc hcd hd he h2.le,h2,h3,h4⟩

theorem shift {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) (t : ℤ) (ht : 1 ≤ t) :
    m (a+t) (b+t) (c+t) (d+t) e 5 ≤ 1 - (5*t + 10*t^2 + 10*t^3 + 5*t^4) := by
  obtain ⟨h1,h2,h3,h4⟩ := lower_moments hab hbc hcd hd he h
  have hc : 0 ≤ (1-e)*t^5 := mul_nonneg (by omega) (by positivity)
  have hA := mul_le_mul_of_nonneg_right (show m a b c d e 1 ≤ -1 by omega) (show 0 ≤ t^4 by positivity)
  have hB := mul_le_mul_of_nonneg_right (show m a b c d e 2 ≤ -1 by omega) (show 0 ≤ t^3 by positivity)
  have hC := mul_le_mul_of_nonneg_right (show m a b c d e 3 ≤ -1 by omega) (show 0 ≤ t^2 by positivity)
  have hD := mul_le_mul_of_nonneg_right (show m a b c d e 4 ≤ -1 by omega) (show 0 ≤ t by omega)
  unfold m at h hA hB hC hD ⊢
  linarith only [h,hA,hB,hC,hD,hc]

theorem no_second_hit {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) (t : ℤ) (ht : 1 ≤ t) :
    m (a+t) (b+t) (c+t) (d+t) e 5 ≤ -29 := by
  have hb := shift hab hbc hcd hd he h t ht
  have h2 : (1:ℤ)^2 ≤ t^2 := by gcongr
  have h3 : (1:ℤ)^3 ≤ t^3 := by gcongr
  have h4 : (1:ℤ)^4 ≤ t^4 := by gcongr
  linarith

end FifthMoments

namespace BalancedGaps
open FifthMoments

def Input (w x y z : ℤ) : Prop := w^5+x^5+y^5+z^5=1 ∧ 1 < |w*x*y*z|

def Size (a b c d : ℤ) : Prop := 1 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b < a

def Canonical (a b c d e s : ℤ) : Prop :=
  Size a b c d ∧ (e=1 ∨ e= -1) ∧ (s=1 ∨ s= -1) ∧ m a b c d e 5 = s

def Sorted (w x y z a b c d : ℤ) : Prop :=
  ∀ f : ℤ → ℤ, f |w|+f |x|+f |y|+f |z| = f a+f b+f c+f d

private theorem comparator (x y : ℤ) : ∃ a b : ℤ,
    |a| = max |x| |y| ∧ |b| = min |x| |y| ∧
    ∀ f : ℤ → ℤ, f a+f b=f x+f y := by
  rcases le_total |y| |x| with h|h
  · exact ⟨x,y,(max_eq_left h).symm,(min_eq_right h).symm,fun _ => rfl⟩
  · exact ⟨y,x,(max_eq_right h).symm,(min_eq_left h).symm,fun _ => add_comm _ _⟩

private theorem sorted_input (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d : ℤ, 1 ≤ |d| ∧ |d| ≤ |c| ∧ |c| ≤ |b| ∧ |b| ≤ |a| ∧
      ∀ f : ℤ → ℤ, f a+f b+f c+f d = f w+f x+f y+f z := by
  obtain ⟨i,j,hi,hj,hij⟩ := comparator w x
  obtain ⟨k,l,hk,hl,hkl⟩ := comparator y z
  obtain ⟨a,u,ha,hu,hau⟩ := comparator i k
  obtain ⟨v,d,hv,hd,hvd⟩ := comparator j l
  obtain ⟨b,c,hb,hc,hbc⟩ := comparator u v
  have hn : w*x*y*z ≠ 0 := by
    have := h.2
    intro hh
    simp [hh] at this
  simp only [ne_eq, mul_eq_zero, not_or] at hn
  have hw : 1 ≤ |w| := by rw [abs_eq_max_neg]; omega
  have hx : 1 ≤ |x| := by rw [abs_eq_max_neg]; omega
  have hy : 1 ≤ |y| := by rw [abs_eq_max_neg]; omega
  have hz : 1 ≤ |z| := by rw [abs_eq_max_neg]; omega
  refine ⟨a,b,c,d,by omega,by omega,by omega,by omega,?_⟩
  intro f
  linarith only [hij f,hkl f,hau f,hvd f,hbc f]

private theorem fifth_jump {a b : ℤ} (hb : 1 ≤ b) (h : b < a) :
    b^5 + 31 ≤ a^5 := by
  have hp : 0 ≤ b-1 := by omega
  have hh : 0 ≤ (b-1)*(5*(b-1)^3+30*(b-1)^2+70*(b-1)+75) := by positivity
  have hle : (b+1)^5 ≤ a^5 := pow_le_pow_left₀ (by omega) (by omega) 5
  linarith only [hh,hle]

private theorem sign_bounds (z : ℤ) : -|z|^5 ≤ z^5 ∧ z^5 ≤ |z|^5 := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    have hh : 0 ≤ z^5 := by positivity
    omega
  · rw [abs_of_nonpos h]
    have hh : 0 ≤ (-z)^5 := pow_nonneg (neg_nonneg.mpr h) 5
    rw [show (-z)^5 = -(z^5) by ring] at hh ⊢
    omega

private theorem isolate {a b c d s : ℤ}
    (hd : 1 ≤ |d|) (hc : |d| ≤ |c|) (hb : |c| ≤ |b|) (ha : |b| ≤ a)
    (hs : s=1 ∨ s= -1) (h : a^5+b^5+c^5+d^5=s) :
    ∃ e, Canonical a |b| |c| |d| e s ∧ m a |b| |c| |d| e 1 = a+b+c+d := by
  have h1 : 1 ≤ |d|^5 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hd 5
  have h2 := pow_le_pow_left₀ (abs_nonneg d) hc 5
  have h3 := pow_le_pow_left₀ (abs_nonneg c) hb 5
  have h4 := pow_le_pow_left₀ (abs_nonneg b) ha 5
  obtain ⟨hcl,hcu⟩ := sign_bounds c
  obtain ⟨hdl,hdu⟩ := sign_bounds d
  have bneg : b < 0 := by
    by_contra! h0
    rw [show b^5 = |b|^5 by rw [abs_of_nonneg h0]] at h
    by_cases he : |d| < a
    · have := fifth_jump hd he
      omega
    · have eq : a = |d| := by omega
      have hm : |b|=a := by omega
      have hk : |c|=a := by omega
      have hc' : c^5=a^5 ∨ c^5= -a^5 := by
        rcases le_total 0 c with h'|h'
        · left; rw [← hk,abs_of_nonneg h']
        · right; rw [← hk,abs_of_nonpos h']; ring
      have hd' : d^5=a^5 ∨ d^5= -a^5 := by
        rcases le_total 0 d with h'|h'
        · left; rw [eq,abs_of_nonneg h']
        · right; rw [eq,abs_of_nonpos h']; ring
      rw [hm] at h
      omega
  have equation := h
  rw [show b^5= -|b|^5 by rw [abs_of_neg bneg]; ring] at equation
  have strict : |b| < a := by
    by_contra! hn
    rw [show |b|=a by omega] at equation
    have hc' : c^5=|c|^5 ∨ c^5= -|c|^5 := by
      rcases le_total 0 c with h'|h'
      · left; rw [abs_of_nonneg h']
      · right; rw [abs_of_nonpos h']; ring
    have hd' : d^5=|d|^5 ∨ d^5= -|d|^5 := by
      rcases le_total 0 d with h'|h'
      · left; rw [abs_of_nonneg h']
      · right; rw [abs_of_nonpos h']; ring
    rcases hc.eq_or_lt with e|e
    · rw [← e] at hc'
      omega
    · have := fifth_jump hd e
      omega
  have cneg : c < 0 := by
    by_contra! h0
    rw [show c^5 = |c|^5 by rw [abs_of_nonneg h0]] at equation
    have := fifth_jump (by omega : 1 ≤ |b|) strict
    omega
  have sz : Size a |b| |c| |d| := ⟨hd,hc,hb,strict⟩
  rcases le_total 0 d with h0|h0
  · refine ⟨1,⟨sz,Or.inl rfl,hs,?_⟩,?_⟩ <;> unfold m <;>
      rw [abs_of_neg bneg, abs_of_neg cneg, abs_of_nonneg h0] <;> linarith only [h]
  · refine ⟨-1,⟨sz,Or.inr rfl,hs,?_⟩,?_⟩ <;> unfold m <;>
      rw [abs_of_neg bneg, abs_of_neg cneg, abs_of_nonpos h0] <;> linarith only [h]

theorem normalize (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) := by
  obtain ⟨a,b,c,d,hd,hc,hb,ha,hf⟩ := sorted_input w x y z h
  have he : a^5+b^5+c^5+d^5=1 := (hf (fun t => t^5)).trans h.1
  have hl : a+b+c+d=w+x+y+z := hf (fun t => t)
  have ho : Sorted w x y z |a| |b| |c| |d| := fun f => (hf (fun t => f |t|)).symm
  rcases le_total 0 a with h0|h0
  · rw [abs_of_nonneg h0] at ha ho
    obtain ⟨e,he',hl'⟩ := isolate hd hc hb ha (Or.inl rfl) he
    exact ⟨a,|b|,|c|,|d|,e,1,ho,he',by linarith only [hl',hl]⟩
  · rw [abs_of_nonpos h0] at ha ho
    have hneg : (-a)^5+(-b)^5+(-c)^5+(-d)^5= -1 := by linear_combination -he
    obtain ⟨e,he',hl'⟩ := isolate (a:= -a) (b:= -b) (c:= -c) (d:= -d)
      (by simpa using hd) (by simpa using hc) (by simpa using hb) (by simpa using ha) (Or.inr rfl) hneg
    simp only [abs_neg] at he' hl'
    exact ⟨-a,|b|,|c|,|d|,e,-1,ho,he',by linarith only [hl',hl]⟩

end BalancedGaps

namespace BalancedGaps
open FifthMoments

private theorem triangle {a b c d e s : ℤ} (hw : Canonical a b c d e s) : a < b+c := by
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  by_contra! hle
  have hc : 1 ≤ c := by omega
  have hb : 1 ≤ b := by omega
  have hc5 : 1 ≤ c^5 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hc 5
  have hd5 := pow_le_pow_left₀ (show 0 ≤ d by omega) hcd 5
  have ha5 := pow_le_pow_left₀ (show 0 ≤ b+c by omega) hle 5
  have h1 := mul_le_mul_of_nonneg_right hbc (show 0 ≤ c^4 by positivity)
  have h2 : 0 ≤ 5*b^4*c+10*b^3*c^2+10*b^2*c^3 := by positivity
  have h3 : 0 ≤ d^5 := by positivity
  unfold m at hw
  rcases he with rfl|rfl <;> rcases hs with rfl|rfl <;>
    linarith only [hw,hc5,hd5,ha5,h1,h2,h3]

theorem gap_of_balance {a b c d e s : ℤ} (hw : Canonical a b c d e s)
    (hl : m a b c d e 1 = s) :
    e=1 ∧ s= -1 ∧ a+d+1=b+c ∧ 10*(2*(a-b)+1)^2 < 2*(a-c)+1 := by
  have ht := triangle hw
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  have hm := (lower_moments hab hbc hcd hd he (hw.le.trans (by omega))).1
  have hs' : s= -1 := by omega
  have he' : e=1 := by
    rcases he with h|h
    · exact h
    · rw [h] at hl
      unfold m at hl
      norm_num at hl
      omega
  subst e s
  unfold m at hw hl
  norm_num at hw hl
  have hlin : a+d+1=b+c := by omega
  have hq := transform a b c d hlin (by omega)
  exact ⟨rfl,rfl,hlin,quadratic_gap _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hq⟩

private theorem fifth_mod30 (x : ℤ) : x^5 % 30 = x % 30 := by
  have he : x^5 % 30 = (x%30)^5 % 30 :=
    Int.ModEq.pow 5 (show x ≡ x % 30 [ZMOD 30] from (Int.emod_emod x 30).symm)
  rw [he]
  have lo := Int.emod_nonneg x (by decide : (30 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 30)
  interval_cases x % 30 <;> norm_num

/-- A necessary disjunction for EVERY nontrivial solution of the original equation.
The variables a,b,c,d are its absolute values in descending order. -/
theorem original_constraint (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) ∧
      (29 ≤ |w+x+y+z| ∨
       (w+x+y+z=1 ∧ e=1 ∧ s= -1 ∧ a+d+1=b+c ∧
        10*(2*(a-b)+1)^2 < 2*(a-c)+1)) := by
  obtain ⟨a,b,c,d,e,s,hs,hc,hl⟩ := normalize w x y z h
  refine ⟨a,b,c,d,e,s,hs,hc,hl,?_⟩
  by_cases hw : 29 ≤ |w+x+y+z|
  · exact Or.inl hw
  · have e1 := h.1
    have e2 := fifth_mod30 w
    have e3 := fifth_mod30 x
    have e4 := fifth_mod30 y
    have e5 := fifth_mod30 z
    rw [abs_eq_max_neg] at hw
    have he : w+x+y+z=1 := by omega
    rw [he,mul_one] at hl
    exact Or.inr ⟨he,gap_of_balance hc hl⟩

/-- Uniform motion with a fixed sign pattern cannot yield a second solution,
even if we allow the sign of the target to flip. -/
theorem same_gaps_unique {a b c d a' b' c' d' e s s' : ℤ}
    (h : Canonical a b c d e s) (h' : Canonical a' b' c' d' e s')
    (h1 : a-b=a'-b') (h2 : b-c=b'-c') (h3 : c-d=c'-d') : d=d' := by
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := h
  obtain ⟨⟨hd',hcd',hbc',hab'⟩,_,hs',hw'⟩ := h'
  rcases lt_trichotomy d d' with hlt|heq|hgt
  · have hn := no_second_hit hab hbc hcd hd he (hw.le.trans (by omega)) (d'-d) (by omega)
    rw [show a+(d'-d)=a' by omega,show b+(d'-d)=b' by omega,
      show c+(d'-d)=c' by omega,show d+(d'-d)=d' by omega] at hn
    omega
  · exact heq
  · have hn := no_second_hit hab' hbc' hcd' hd' he (hw'.le.trans (by omega)) (d-d') (by omega)
    rw [show a'+(d-d')=a by omega,show b'+(d-d')=b by omega,
      show c'+(d-d')=c by omega,show d'+(d-d')=d by omega] at hn
    omega

end BalancedGaps

namespace AllGaps
open BalancedGaps FifthMoments

def L (t p q n : ℤ) : ℤ :=
  let S := p^2+q^2
  let g := 4*p*q-t*n
  4*g*n^3 + 4*S*g*n + 10*t^2*g*n + 3*t^3*n^2 -
    t*g^2 - 4*t*S^2 - 20*t*S*n^2 - 8*t^3*S

def residue (t p q n : ℤ) : ℤ :=
  let g := 4*p*q-t*n
  500*t^2*(p^2+q^2) - 100*t*g*n - 16*g^2 - 75*t^4

def factor (t g n S : ℤ) := (50*t*n-4*g)^2 + 500*t^2*S + 1075*t^4

def cost (t g n s : ℤ) :=
  4800*g^3*t*n - 256*g^4 + 547500*g*t^5*n - 80900*g^2*t^4 - 130625*t^8 - 12800000*s*t^3

set_option maxHeartbeats 1000000 in
theorem algebra (t p q n g S s : ℤ) (eg : g=4*p*q-t*n) (es : S=p^2+q^2)
    (he : 5*L t p q n = 4*t^5+1024*s) :
    residue t p q n * factor t g n S = cost t g n s := by
  subst g S
  unfold residue factor cost
  unfold L at he
  dsimp only at he ⊢
  linear_combination -12500*t^3 * he

set_option maxHeartbeats 1000000 in
theorem from_powers (a b c d t s : ℤ) (ht : t=b+c-a-d)
    (he : a^5+d^5-b^5-c^5=s) :
    5*L t (2*(a-b)+t) (2*(a-c)+t) (2*(b+c)-t) = 4*t^5+1024*s := by
  subst t
  unfold L
  dsimp only
  linear_combination 1024 * he

theorem parity (t p q n : ℤ) (ht : t%2=1) : residue t p q n ≠ 0 := by
  unfold residue
  dsimp only
  have e : t^4 % 2 = 1 := by
    have hu : t^4 % 2 = (t%2)^4 % 2 :=
      Int.ModEq.pow 4 (show t ≡ t%2 [ZMOD 2] from (Int.emod_emod t 2).symm)
    rw [hu,ht]; decide
  simp only [mul_assoc]
  omega

set_option maxHeartbeats 800000 in
theorem g_bounds (t p q n g S s : ℤ) (ht : 1 ≤ t) (hp : 30*t^2 ≤ p) (hq : p ≤ q)
    (hn : q ≤ n) (hs : s=1 ∨ s= -1) (eg : g=4*p*q-t*n) (es : S=p^2+q^2)
    (he : 5*L t p q n = 4*t^5+1024*s) : 0 < g ∧ g*n < 5*t*S := by
  have tp : t ≤ t^2 := by nlinarith
  have pt : 30 ≤ p := by omega
  have npos : 30 ≤ n := by omega
  have s0 : 1800 ≤ S := by nlinarith [sq_nonneg (q-30),sq_nonneg (p-30)]
  have st : t^2 ≤ S := by nlinarith [sq_nonneg q]
  have st' : t^2 ≤ n^2 := by nlinarith
  have e : 5*(4*g*n^3 + 4*S*g*n + 10*t^2*g*n + 3*t^3*n^2 -
             t*g^2 - 4*t*S^2 - 20*t*S*n^2 - 8*t^3*S) = 4*t^5 + 1024*s := by
    rw [eg,es]
    exact he
  have enough : 1024 ≤ t*S*n^2 := by
    have hh : 1 ≤ n^2 := by nlinarith
    have hh' := mul_le_mul ht s0 (by decide) (by omega)
    linarith only [mul_le_mul hh' hh (by decide) (by positivity : 0 ≤ t*S)]
  have hg : 0 < g := by
    by_contra! ng
    have h1 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ n^3 by positivity)
    have h2 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ S*n by positivity)
    have h3 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ t^2*n by positivity)
    have h4 := mul_le_mul_of_nonneg_right st (show 0 ≤ t*n^2 by positivity)
    have h5 : 0 ≤ t*g^2+4*t*S^2+8*t^3*S := by positivity
    have h6 : 0 ≤ t^5 := by positivity
    linarith only [e,enough,h1,h2,h3,h4,h5,h6,show -1 ≤ s by omega]
  refine ⟨hg,?_⟩
  by_contra! hl
  have hgS : g ≤ 2*S := by nlinarith [sq_nonneg (p-q),show 0 ≤ t*n by positivity]
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ S by omega)
  have h3 := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hgS 2) (show 0 ≤ t by omega)
  have h5 := mul_le_mul_of_nonneg_right st (show 0 ≤ t^3 by positivity)
  have h6 : 1024 ≤ t*S^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (1800:ℤ) by decide) s0 2
    linarith only [mul_le_mul ht hh (by decide) (by omega)]
  linarith only [e,h1,h2,h3,h4,h5,h6,show s ≤ 1 by omega,
    show 0 ≤ t^3*S by positivity, show 0 ≤ t^3*n^2 by positivity]

end AllGaps

namespace AllGaps
open BalancedGaps FifthMoments

private theorem size_bounds (t p q n g : ℤ) (ht : 1 ≤ t) (hp : 30*t^3 ≤ p)
    (hq : p ≤ q) (hn : q ≤ n) (eg : g=4*p*q-t*n) (hg : 0 < g)
    (hl : g*n < 5*t*(p^2+q^2)) :
    7*p*q ≤ 2*t*n ∧ g*p ≤ 3*t^2*q ∧ 1000*g*t^3 ≤ n ∧ 3150*t^5 ≤ n := by
  have t3 : t ≤ t^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ (3:ℕ))
  have pp : 30 ≤ p := by omega
  have qp : 0 < q := by omega
  have pq := pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2
  have hpq := mul_le_mul_of_nonneg_left pq (show 0 ≤ t by omega)
  have hb : g < 10*t*q := by
    apply lt_of_mul_lt_mul_right _ qp.le
    linarith only [hl,hpq,mul_le_mul_of_nonneg_left hn hg.le]
  have h1 : 7*p*q ≤ 2*t*n := by
    linarith only [eg,hb,mul_le_mul_of_nonneg_right (show 30*t ≤ p by omega) qp.le,
      show 0 ≤ t*q by positivity]
  have h2 : g*p ≤ 3*t^2*q := by
    apply le_of_mul_le_mul_right _ qp
    linarith only [mul_le_mul_of_nonneg_right h1 hg.le,
      mul_lt_mul_of_pos_left hl (show 0 < t by omega),
      mul_le_mul_of_nonneg_left pq (sq_nonneg t),show 0 ≤ t^2*q^2 by positivity]
  have hpp := pow_le_pow_left₀ (show 0 ≤ 30*t^3 by positivity) hp 2
  have h3 : 1000*g*t^3 ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < t^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hpp hg.le,
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ p by omega),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg t),show 0 ≤ g*t^6 by positivity]
  have h4 : 3150*t^5 ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < t by omega)
    linarith only [hpp,h1,mul_le_mul_of_nonneg_left hq (show 0 ≤ p by omega)]
  exact ⟨h1,h2,h3,h4⟩

private theorem cube (t p q n g : ℤ) (ht : 1 ≤ t) (hp : 30*t^3 ≤ p)
    (hq : p ≤ q) (hg : 0 < g) (hl : g*n < 5*t*(p^2+q^2))
    (h1 : 7*p*q ≤ 2*t*n) (h2 : g*p ≤ 3*t^2*q) (h3 : 1000*g*t^3 ≤ n)
    (small : 2*t^3*q ≤ p^2) : 3*g^3 ≤ t*n := by
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have qp : 0 < q := by omega
  by_cases large : 5*p ≤ q
  · have hr := pow_le_pow_left₀ (show 0 ≤ 5*p by positivity) large 2
    have hgp : 2*g*p ≤ 3*t^2*q := by
      apply le_of_mul_le_mul_right _ qp
      linarith only [mul_le_mul_of_nonneg_right h1 hg.le,
        mul_lt_mul_of_pos_left hl (show 0 < t by omega),
        mul_le_mul_of_nonneg_left hr (sq_nonneg t),show 0 ≤ t^2*q^2 by positivity]
    have hcube := pow_le_pow_left₀ (show 0 ≤ 2*g*p by positivity) hgp 3
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2*t^3*q by positivity) small 2
    apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
    linarith only [hcube,mul_le_mul_of_nonneg_right hsq qp.le,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ p^3 by positivity),show 0 ≤ p^4*q by positivity]
  · have hgp : g ≤ 15*t^2 := by
      apply le_of_mul_le_mul_right _ pp
      linarith only [h2,mul_le_mul_of_nonneg_left (le_of_not_ge large) (sq_nonneg t)]
    have hh := pow_le_pow_left₀ hg.le hgp 2
    linarith only [mul_le_mul_of_nonneg_right hh hg.le,
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ t by omega),show 0 ≤ g*t^4 by positivity]

private theorem squeeze (t n g S s : ℤ) (ht : 1 ≤ t) (hg : 0 < g)
    (hs : s=1 ∨ s= -1) (hS : 0 ≤ S) (h3 : 1000*g*t^3 ≤ n) (h4 : 3150*t^5 ≤ n)
    (hc : 3*g^3 ≤ t*n) : 0 < cost t g n s ∧ cost t g n s < factor t g n S := by
  have htp : 1 ≤ t^3 := one_le_pow₀ ht
  have ht5 : t^3 ≤ t^5 := pow_le_pow_right₀ ht (by decide)
  have hn : 0 < n := by omega
  have tg : 1000*g ≤ t*n := by
    have hh := mul_le_mul_of_nonneg_left htp hg.le
    nlinarith only [h3,hh,mul_le_mul_of_nonneg_right ht hn.le]
  have l1 : 0 ≤ g^3*(4800*t*n-256*g) := mul_nonneg (by positivity) (by linarith only [tg,hg])
  have l2 : 0 ≤ g*t^4*(547500*t*n-80900*g-400000*t*n) :=
    mul_nonneg (by positivity) (by linarith only [tg,hg])
  have lc : 100*t^8 ≤ g*t^5*n := by
    linarith only [mul_le_mul_of_nonneg_left (show 100*t^3 ≤ n by omega)
      (show 0 ≤ t^5 by positivity),mul_le_mul_of_nonneg_right (show 1 ≤ g by omega)
      (show 0 ≤ t^5*n by positivity)]
  have t8 : t^3 ≤ t^8 := pow_le_pow_right₀ ht (by decide)
  have hbase : 0 < t^3 := by positivity
  have lo : 0 < cost t g n s := by
    unfold cost
    rcases hs with rfl|rfl <;> linarith only [l1,l2,lc,t8,hbase]
  have highK : 2401*t^2*n^2 ≤ factor t g n S := by
    have hx : 49*t*n ≤ 50*t*n-4*g := by linarith only [tg,hg]
    unfold factor
    linarith only [pow_le_pow_left₀ (show 0 ≤ 49*t*n by positivity) hx 2,
      show 0 ≤ t^2*S by positivity,show 0 ≤ t^4 by positivity]
  have hot : 3150 ≤ n := by omega
  have hh : 3150*t ≤ n := by
    have := pow_le_pow_right₀ ht (by decide : 1 ≤ (5:ℕ))
    simp only [pow_one] at this
    omega
  have hv : 9900000*t^3 ≤ t^2*n^2 := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hot hh (by positivity) hn.le)
      (sq_nonneg t),hbase]
  refine ⟨lo,?_⟩
  unfold cost
  have hu := mul_le_mul_of_nonneg_right hc (show 0 ≤ t*n by positivity)
  have hw := mul_le_mul_of_nonneg_right h3 (show 0 ≤ t^2*n by positivity)
  rcases hs with rfl|rfl <;> linarith only [highK,hv,hbase,hu,hw,
    show 0 ≤ g^4 by positivity,show 0 ≤ g^2*t^4 by positivity,
    show 0 ≤ t^8 by positivity]

theorem universal_gap (t p q n s : ℤ) (ht : 1 ≤ t)
    (hq : p ≤ q) (hn : q ≤ n) (hs : s=1 ∨ s= -1)
    (he : 5*L t p q n = 4*t^5+1024*s) :
    p < 30*t^3 ∨ p^2 < 2*t^3*q := by
  by_contra! bad
  obtain ⟨hp,small⟩ := bad
  let g := 4*p*q-t*n
  let S := p^2+q^2
  have hpp : 30*t^2 ≤ p := by
    linarith only [hp,pow_le_pow_right₀ ht (by decide : 2 ≤ (3:ℕ))]
  obtain ⟨hg,hl⟩ := g_bounds t p q n g S s ht hpp hq hn hs rfl rfl he
  obtain ⟨h1,h2,h3,h4⟩ := size_bounds t p q n g ht hp hq hn rfl hg hl
  have hc := cube t p q n g ht hp hq hg hl h1 h2 h3 small
  obtain ⟨lo,hi⟩ := squeeze t n g S s ht hg hs (by unfold S; positivity) h3 h4 hc
  have e := algebra t p q n g S s rfl rfl he
  have hk := lo.trans hi
  have hd : 0 < residue t p q n := pos_of_mul_pos_left (e.symm ▸ lo : 0 < residue t p q n * factor t g n S) hk.le
  have := mul_le_mul_of_nonneg_right (show 1 ≤ residue t p q n by omega) hk.le
  linarith only [e,hi,this]

/-- With A>B≥C≥D the descending absolute values and T the absolute
value of the signed sum, the new constraint controls two scaled gaps. -/
def Restricted (a b c t : ℤ) : Prop :=
  let p := 2*(a-b)+t
  let q := 2*(a-c)+t
  p < 30*t^3 ∨ p^2 < 2*t^3*q

theorem all_inputs (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) ∧ Restricted a b c |w+x+y+z| ∧
      (29 ≤ |w+x+y+z| ∨
       (w+x+y+z=1 ∧ e=1 ∧ s= -1 ∧ a+d+1=b+c ∧
        10*(2*(a-b)+1)^2 < 2*(a-c)+1)) := by
  obtain ⟨a,b,c,d,e,s,hsort,hw,hl,hspecial⟩ := original_constraint w x y z h
  refine ⟨a,b,c,d,e,s,hsort,hw,hl,?_,hspecial⟩
  let t := |w+x+y+z|
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  have hm := (lower_moments hab hbc hcd hd he (hw.le.trans (by omega))).1
  have ht : t=b+c-a-e*d := by
    unfold t
    unfold m at hl hm
    rw [abs_eq_max_neg]
    rcases hs with rfl|rfl <;> norm_num at hl hm <;> omega
  have ht1 : 1 ≤ t := by
    unfold m at hm
    norm_num at hm
    omega
  have eq : a^5+(e*d)^5-b^5-c^5=s := by
    unfold m at hw
    rcases he with rfl|rfl <;> linear_combination hw
  have hx := from_powers a b c (e*d) t s ht eq
  have hcn : 2*(a-c)+t ≤ 2*(b+c)-t := by
    rcases he with rfl|rfl <;> norm_num at ht <;> omega
  exact universal_gap t _ _ _ s ht1 (by omega) hcn hs hx

end AllGaps

namespace GlobalCubic
open AllGaps

def step (t p q n : ℤ) := 4*p*(4*p*q-t*n)-5*t^2*q
def indexGap (t p q n : ℤ) :=
  80*(step t p q n)^2 -147*t^2*residue t p q n-1050*t^6

private theorem odd8 (z : ℤ) (hz : z%2=1) : z^2%8=1 := by
  have hh : z^2 % 8 = (z%8)^2 % 8 :=
    Int.ModEq.pow 2 (show z ≡ z % 8 [ZMOD 8] from (Int.emod_emod z 8).symm)
  rw [hh]
  have hi : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases hi with h|h|h|h <;> rw [h] <;> norm_num

theorem obstruction (t p q n : ℤ) (ht : t%2=1) (hp : p%2=1)
    (hq : q%2=1) (hn : n%2=1) :
    indexGap t p q n ≠ 0 ∧
    indexGap t p q n * residue t p q n - 1875*t^10 ≠ 0 := by
  let T := residue t p q n
  let k := step t p q n
  have ht2 := odd8 t ht
  have h1 := odd8 p hp
  have h2 := odd8 q hq
  have h3 := odd8 n hn
  have h4 : t^4%8=1 := by
    rw [show t^4=t^2*t^2 by ring,Int.mul_emod,ht2]; decide
  have h5 : T%8=1 := by
    have hx : t*(4*p*q-t*n)*n%2=1 := by
      have e : (4*p*q-t*n)%2=1 := by
        rw [Int.sub_emod,Int.mul_emod (t) n,ht,hn,mul_assoc 4 p q]
        omega
      rw [Int.mul_emod,Int.mul_emod t,ht,e,hn]; decide
    have hy : (t^2*(p^2+q^2))%2=0 := by
      have h : (p^2+q^2)%2=0 := by omega
      rw [Int.mul_emod,h]; simp
    have e : T=500*(t^2*(p^2+q^2))-100*(t*(4*p*q-t*n)*n)-16*(4*p*q-t*n)^2-75*t^4 := by
      unfold T residue; ring
    omega
  have hk : k%2=1 := by
    have h : (t^2*q)%2=1 := by
      rw [Int.mul_emod,show t^2%2=1 by omega,hq]; decide
    unfold k step
    rw [mul_assoc 4 p,mul_assoc 5 (t^2)]
    omega
  have h6 : t^6%2=1 := by
    rw [show t^6=t^4*t^2 by ring,Int.mul_emod,show t^4%2=1 by omega,
      show t^2%2=1 by omega]; decide
  have hh : (t^2*T)%2=1 := by
    rw [Int.mul_emod,show t^2%2=1 by omega,show T%2=1 by omega]; decide
  constructor
  · change 80*k^2-147*t^2*T-1050*t^6 ≠ 0
    rw [mul_assoc 147]
    omega
  · have hi : indexGap t p q n*T-1875*t^10 =
        80*k^2*T-3*t^2*(7*T+25*t^4)^2 := by
      unfold indexGap k T; ring
    have he : (7*T+25*t^4)%8=0 := by omega
    obtain ⟨r,hr⟩ : 8 ∣ 7*T+25*t^4 := by omega
    have ho : (k^2*T)%2=1 := by
      have h := odd8 k hk
      rw [Int.mul_emod,show k^2%2=1 by omega,show T%2=1 by omega]; decide
    change indexGap t p q n*T-1875*t^10 ≠ 0
    rw [hi,hr,show 80*k^2*T-3*t^2*(8*r)^2=80*(k^2*T)-192*(t^2*r^2) by ring]
    omega
end GlobalCubic

namespace GlobalCubic

def den (x y h : ℚ) := (200-54*h*x)^2+500*x*(1+y)+1075*x^2*y
def num (x y h c : ℚ) :=
  19200*h^3-5056*h^4*x+2190000*h*y-628400*h^2*x*y+c*x*y^2

theorem den_bound (x y h : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : x ≤ 1/1000) (h2 : y ≤ 1/1000) (hh : 0 ≤ h) (h3 : h ≤ 3) :
    39000 ≤ den x y h ∧ |den x y h - 40000| ≤ 70000*x := by
  have h4 : h*x ≤ 3*x := by gcongr
  have h5 := mul_nonneg hh hx
  have h6 : x*(1+y) ≤ x*2 := by gcongr; linarith
  have h7 : x^2*y ≤ x := by
    have u : x^2 ≤ x := by nlinarith
    exact (mul_le_mul u (show y ≤ 1 by linarith) hy hx).trans (by simp)
  unfold den
  have lo : 0 ≤ x*(1+y) := by positivity
  have hi : (200-54*h*x)^2 ≤ 200^2 := by
    apply pow_le_pow_left₀ <;> linarith
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith only [h1,h4,lo,show 0 ≤ x^2*y by positivity,sq_nonneg (h*x)]
  · nlinarith only [hx,h4,lo,show 0 ≤ x^2*y by positivity,sq_nonneg (h*x)]
  · linarith only [hi,h6,h7,hx]

theorem num_bound (x y h c : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h2 : y ≤ 1/1000) (hh : 0 ≤ h) (h3 : h ≤ 3) (hc : |c| ≤ 13000000) :
    |num x y h c - 19200*h^3| ≤ 7000000*(x+y) := by
  have h4 : h^4*x ≤ 3^4*x := by gcongr
  have h5 : h*y ≤ 3*y := by gcongr
  have h6 : h^2*x*y ≤ 3^2*x*1 := by gcongr; linarith
  have h7 : |c*x*y^2| ≤ 13000000*x*(1/1000)^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (sq_nonneg y)]
    gcongr
  unfold num
  rw [abs_le] at h7 ⊢
  constructor <;> linarith only [hx,hy,h4,h5,h6,h7,show 0 ≤ h^4*x by positivity,
    show 0 ≤ h*y by positivity,show 0 ≤ h^2*x*y by positivity]

theorem tau_bound (x y h c f : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : x ≤ 1/1000) (h2 : y ≤ 1/1000) (hh : 0 ≤ h) (h3 : h ≤ 3)
    (hc : |c| ≤ 13000000) (he : f*den x y h=num x y h c)
    (ez : 100*(4*h-5)=500*y+84*h^2*x-75*x*y-f*x^2) :
    |f-15/16| ≤ 600*(x+y) ∧ |f| ≤ 3 ∧ |h-5/4| ≤ 4*(x+y) := by
  obtain ⟨hl,hu⟩ := den_bound x y h hx hy h1 h2 hh h3
  have hn := num_bound x y h c hx hy h2 hh h3 hc
  have ha : |f| ≤ 100 := by
    rw [abs_le] at hn
    rw [abs_le]
    have hp : 0 < den x y h := by linarith
    constructor
    · apply le_of_mul_le_mul_right _ hp
      linarith only [hn,he,h1,h2,hl,show 0 ≤ h^3 by positivity]
    · apply le_of_mul_le_mul_right _ hp
      linarith only [hn,he,h1,h2,hl,pow_le_pow_left₀ hh h3 3]
  have hd : |h-5/4| ≤ 4*(x+y) := by
    have h4 : h^2*x ≤ 3^2*x := by gcongr
    have h5 : x*y ≤ x*1 := by gcongr; linarith
    have h6 : |f*x^2| ≤ 100*x := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
      have u : x^2 ≤ x := by nlinarith
      gcongr
    rw [abs_le] at h6 ⊢
    constructor <;> linarith only [ez,h4,h5,h6,hx,hy,
      show 0 ≤ h^2*x by positivity,show 0 ≤ x*y by positivity]
  have hu3 : |h^3-(5/4)^3| ≤ 60*(x+y) := by
    rw [show h^3-(5/4)^3=(h-5/4)*(h^2+5/4*h+(5/4)^2) by ring,
        abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ h^2+5/4*h+(5/4)^2)]
    have e : h^2+5/4*h+(5/4)^2 ≤ 15 := by nlinarith
    linarith only [mul_le_mul hd e (by positivity) (by positivity)]
  have hf : |f-15/16| ≤ 600*(x+y) := by
    have e := mul_le_mul_of_nonneg_right hl (abs_nonneg (f-15/16))
    rw [mul_comm (den x y h),← abs_of_pos (show 0 < den x y h by linarith),
      ← abs_mul] at e
    rw [abs_le] at hn hu hu3
    have e1 : |(f-15/16)*den x y h| ≤ 9000000*(x+y) := by
      rw [abs_le]
      constructor <;> linarith only [he,hu3,hn,hu,hx,hy]
    linarith only [e,e1,hx,hy]
  refine ⟨hf,?_,hd⟩
  rw [abs_le] at hf ⊢
  constructor <;> linarith
end GlobalCubic

namespace GlobalCubic

theorem index_error (x y h f j : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (h3 : h ≤ 3)
    (ez : 100*(4*h-5)=500*y+84*h^2*x-75*x*y-f*x^2)
    (ej : j*x*y=80*(4*h-5)^2-147*f*x^2-1050*x*y)
    (hf : |f-15/16| ≤ 600*(x+y)) (hf3 : |f| ≤ 3)
    (hd : |h-5/4| ≤ 4*(x+y)) :
    |j*x*y-2000*y^2| ≤ 120000*x*(x+y)^2 := by
  let b := 5*y+21/16*x
  have hq : |h^2-25/16| ≤ 20*(x+y) := by
    rw [show h^2-25/16=(h-5/4)*(h+5/4) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h+5/4)]
    linarith only [mul_le_mul hd (show h+5/4 ≤ 5 by linarith) (by positivity) (by positivity)]
  have hz : |4*h-5-b| ≤ 18*x*(x+y) := by
    have e1 := mul_le_mul_of_nonneg_right hq hx
    have e2 := mul_le_mul_of_nonneg_right hf3 (sq_nonneg x)
    rw [← abs_of_nonneg hx,← abs_mul] at e1
    rw [← abs_of_nonneg (sq_nonneg x),← abs_mul] at e2
    simp only [abs_of_nonneg hx,abs_of_nonneg (sq_nonneg x)] at e1 e2
    rw [abs_le] at e1 e2 ⊢
    unfold b
    constructor <;> linarith only [e1,e2,ez,sq_nonneg x,mul_nonneg hx hy]
  have hb : |4*h-5+b| ≤ 21*(x+y) := by
    rw [abs_le] at hd ⊢
    unfold b
    constructor <;> linarith only [hd,hx,hy]
  have hs := mul_le_mul hz hb (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at hs
  have ht := mul_le_mul_of_nonneg_right hf (sq_nonneg x)
  rw [← abs_of_nonneg (sq_nonneg x),← abs_mul,abs_le] at ht
  simp only [abs_of_nonneg (sq_nonneg x)] at ht
  unfold b at hs
  rw [abs_le]
  constructor <;> linarith only [hs,ht,ej,show 0 ≤ x^3 by positivity,
    show 0 ≤ x^2*y by positivity,show 0 ≤ x*y^2 by positivity]

theorem product_error (x y f j : ℚ) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hf : |f-15/16| ≤ 600*(x+y)) (hf3 : |f| ≤ 3)
    (hj : |j*x*y-2000*y^2| ≤ 120000*x*(x+y)^2) :
    |j*x*y*f-1875*y^2| ≤ 360000*x*(x+y)^2+1200000*(x+y)*y^2 := by
  have e := mul_le_mul hj hf3 (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at e
  have d := mul_le_mul_of_nonneg_right hf (sq_nonneg y)
  rw [← abs_of_nonneg (sq_nonneg y),← abs_mul,abs_le] at d
  simp only [abs_of_nonneg (sq_nonneg y)] at d
  rw [abs_le]
  constructor <;> linarith only [e,d]
end GlobalCubic

namespace GlobalCubic

theorem squeeze (t x y f j : ℚ) (ht : 1 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (hsmall : 100000000000000*t^22*x ≤ 1) (hupper : y ≤ 4*t^4*x)
    (hlower : 1000000*t^6*x^2 ≤ y)
    (hj : |j*x*y-2000*y^2| ≤ 120000*x*(x+y)^2)
    (he : |j*x*y*f-1875*y^2| ≤ 360000*x*(x+y)^2+1200000*(x+y)*y^2)
    (hj1 : x*y ≤ t^6*|j*x*y|) (he1 : y^2 ≤ t^10*|j*x*y*f-1875*y^2|) :
    False := by
  have ht4 : 1 ≤ t^4 := one_le_pow₀ ht
  have ht6 : 1 ≤ t^6 := one_le_pow₀ ht
  by_cases hc : 4000*t^6*y ≤ x
  · have hxy : y ≤ x := by
      linarith only [hc,mul_le_mul_of_nonneg_right ht6 hy.le,hy]
    have hab : |j*x*y| ≤ 120000*x*(x+y)^2+2000*y^2 := by
      rw [abs_le] at hj ⊢
      constructor <;> linarith only [hj,sq_nonneg y]
    have h2 := pow_le_pow_left₀ (show 0 ≤ x+y by positivity) (show x+y ≤ 2*x by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t^6*x by positivity)
    linarith only [hj1,h3,mul_le_mul_of_nonneg_left hab (show 0 ≤ t^6 by positivity),
      mul_le_mul_of_nonneg_right hc hy.le,mul_le_mul_of_nonneg_right hlower hx.le,
      show 0 < t^6*x^3 by positivity]
  · have h1 : x+y ≤ 4001*t^6*y := by
      linarith only [hc,mul_le_mul_of_nonneg_right ht6 hy.le]
    have h2 : x+y ≤ 5*t^4*x := by
      linarith only [hupper,mul_le_mul_of_nonneg_right ht4 hx.le]
    have h3 := pow_le_pow_left₀ (show 0 ≤ x+y by positivity) h1 2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ t^10*x by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t^10*y^2 by positivity)
    have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 14 ≤ (22:ℕ)))
        (show 0 ≤ x*y^2 by positivity)
    linarith only [he1,h4,h5,h6,mul_le_mul_of_nonneg_left he (show 0 ≤ t^10 by positivity),
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg y),show 0 < y^2 by positivity]
end GlobalCubic

namespace GlobalCubic

set_option maxHeartbeats 1500000 in
theorem normalized (t p q n g s T I : ℚ) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (eg : g=4*p*q-t*n)
    (et : T=500*t^2*(p^2+q^2)-100*t*g*n-16*g^2-75*t^4)
    (ei : I=80*(4*p*g-5*t^2*q)^2-147*t^2*T-1050*t^6)
    (eq : T*((50*t*n-4*g)^2+500*t^2*(p^2+q^2)+1075*t^4)=
      4800*g^3*t*n-256*g^4+547500*g*t^5*n-80900*g^2*t^4-130625*t^8-12800000*s*t^3) :
    let x := t^2/p^2
    let y := p^2/q^2
    let h := g*p/(t^2*q)
    let c := -130625-12800000*s/t^5
    let f := T*p^4/(t^6*q^2)
    let j := I/t^6
    f*den x y h=num x y h c ∧
    100*(4*h-5)=500*y+84*h^2*x-75*x*y-f*x^2 ∧
    j*x*y=80*(4*h-5)^2-147*f*x^2-1050*x*y := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold den num
    have hn : t*n=4*p*q-g := by linarith only [eg]
    have eq' : T*((200*p*q-54*g)^2+500*t^2*(p^2+q^2)+1075*t^4)=
        4800*g^3*(4*p*q-g)-256*g^4+547500*g*t^4*(4*p*q-g)-80900*g^2*t^4-
        130625*t^8-12800000*s*t^3 := by
      rw [← hn,show 200*p*q-54*g=50*t*n-4*g by linarith only [hn]]
      convert eq using 1
      ring
    field_simp
    ring_nf at eq' ⊢
    all_goals assumption
  · rw [et]
    field_simp
    linear_combination -100*g*eg
  · rw [ei]
    field_simp
end GlobalCubic

namespace GlobalCubic

theorem gap_for_rationals (t p q n g s T I : ℚ) (ht : 1 ≤ t) (hp : 0 < p) (hq : 0 < q)
    (hs : s=1 ∨ s= -1) (hg : 0 < g) (hg3 : g*p ≤ 3*t^2*q)
    (hl : 10000000*t^12 ≤ p) (hu : p^2 ≤ 2*t^3*q) (hq3 : 1000*t^5*q ≤ p^3)
    (hI : 1 ≤ |I|) (hIT : 1 ≤ |I*T-1875*t^10|)
    (eg : g=4*p*q-t*n)
    (et : T=500*t^2*(p^2+q^2)-100*t*g*n-16*g^2-75*t^4)
    (ei : I=80*(4*p*g-5*t^2*q)^2-147*t^2*T-1050*t^6)
    (eq : T*((50*t*n-4*g)^2+500*t^2*(p^2+q^2)+1075*t^4)=
      4800*g^3*t*n-256*g^4+547500*g*t^5*n-80900*g^2*t^4-130625*t^8-12800000*s*t^3) :
    False := by
  let x := t^2/p^2
  let y := p^2/q^2
  let h := g*p/(t^2*q)
  let c := -130625-12800000*s/t^5
  let f := T*p^4/(t^6*q^2)
  let j := I/t^6
  have ht' : 0 < t := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hh : 0 < h := by unfold h; positivity
  have hh3 : h ≤ 3 := by
    unfold h
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hg3]
  have hc : |c| ≤ 13000000 := by
    unfold c
    have e : (1:ℚ) ≤ t^5 := one_le_pow₀ ht
    rw [abs_le]
    rcases hs with rfl|rfl <;> constructor <;> field_simp <;> linarith only [e]
  have hsmall : 100000000000000*t^22*x ≤ 1 := by
    have h0 := pow_le_pow_left₀ (show 0 ≤ 10000000*t^12 by positivity) hl 2
    unfold x
    field_simp
    linarith only [h0]
  have hupper : y ≤ 4*t^4*x := by
    have h0 := pow_le_pow_left₀ (sq_nonneg p) hu 2
    unfold y x
    field_simp
    linarith only [h0]
  have hlower : 1000000*t^6*x^2 ≤ y := by
    have h0 := pow_le_pow_left₀ (show 0 ≤ 1000*t^5*q by positivity) hq3 2
    unfold x y
    field_simp
    linarith only [h0]
  have h1 : x ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=22)) hx.le,hsmall]
  have h2 : y ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (by decide : 4 ≤ (22:ℕ))) hx.le,hsmall,hupper]
  obtain ⟨he,ez,ej⟩ := normalized t p q n g s T I ht' hp hq eg et ei eq
  obtain ⟨hf,hf3,hd⟩ := tau_bound x y h c f hx.le hy.le h1 h2 hh.le hh3 hc he ez
  have hj := index_error x y h f j hx.le hy.le hh.le hh3 ez ej hf hf3 hd
  have herr := product_error x y f j hx.le hy.le hf hf3 hj
  apply squeeze t x y f j ht hx hy hsmall hupper hlower hj herr
  · rw [← abs_of_pos (show 0 < t^6 by positivity),← abs_mul,
      show t^6*(j*x*y)=I*(x*y) by unfold j; field_simp,
      abs_mul,abs_of_pos (mul_pos hx hy)]
    exact le_mul_of_one_le_left (by positivity) hI
  · rw [← abs_of_pos (show 0 < t^10 by positivity),← abs_mul,
      show t^10*(j*x*y*f-1875*y^2)=(I*T-1875*t^10)*y^2 by unfold j x y f; field_simp,
      abs_mul,abs_of_pos (show 0 < y^2 by positivity)]
    exact le_mul_of_one_le_left (by positivity) hIT

end GlobalCubic

namespace GlobalCubic
open AllGaps BalancedGaps FifthMoments

theorem general_gap (t p q n s : ℤ) (ht : 1 ≤ t)
    (ht2 : t%2=1) (hp2 : p%2=1) (hq2 : q%2=1) (hn2 : n%2=1)
    (hq : p ≤ q) (hn : q ≤ n) (hs : s=1 ∨ s= -1)
    (he : 5*L t p q n = 4*t^5+1024*s) :
    p < 10000000*t^12 ∨ p^3 < 1000*t^5*q := by
  by_contra! bad
  obtain ⟨hp,small⟩ := bad
  have ht12 : 1 ≤ t^12 := one_le_pow₀ ht
  have hp3 : 30*t^3 ≤ p := by
    linarith only [hp,ht12,pow_le_pow_right₀ ht (by decide : 3 ≤ (12:ℕ))]
  have hpp : 30*t^2 ≤ p := by
    linarith only [hp3,pow_le_pow_right₀ ht (by decide : 2 ≤ (3:ℕ))]
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hu := ((universal_gap t p q n s ht hq hn hs he).resolve_left (by omega)).le
  let g := 4*p*q-t*n
  let T := residue t p q n
  let I := indexGap t p q n
  obtain ⟨hg,hl⟩ := g_bounds t p q n g _ s ht hpp hq hn hs rfl rfl he
  have hg3 := (AllGaps.size_bounds t p q n g ht hp3 hq hn rfl hg hl).2.1
  have hobs : I ≠ 0 ∧ I*T-1875*t^10 ≠ 0 := obstruction t p q n ht2 hp2 hq2 hn2
  have hI : 1 ≤ |I| := by rw [abs_eq_max_neg]; omega
  have hIT : 1 ≤ |I*T-1875*t^10| := by rw [abs_eq_max_neg]; omega
  have et : T=500*t^2*(p^2+q^2)-100*t*g*n-16*g^2-75*t^4 := rfl
  have ei : I=80*(4*p*g-5*t^2*q)^2-147*t^2*T-1050*t^6 := rfl
  have eg : g=4*p*q-t*n := rfl
  have e := algebra t p q n g (p^2+q^2) s rfl rfl he
  unfold factor cost at e
  apply gap_for_rationals t p q n g s T I
  · exact_mod_cast ht
  · exact_mod_cast hp0
  · exact_mod_cast hq0
  · exact_mod_cast hs
  · exact_mod_cast hg
  · exact_mod_cast hg3
  · exact_mod_cast hp
  · exact_mod_cast hu
  · exact_mod_cast small
  · exact_mod_cast hI
  · exact_mod_cast hIT
  · exact_mod_cast eg
  · exact_mod_cast et
  · exact_mod_cast ei
  · exact_mod_cast e

theorem simple_gap (t p q : ℤ) (ht : 1 ≤ t) (hp : 0 < p) (hq : p ≤ q)
    (hold : p < 30*t^3 ∨ p^2 < 2*t^3*q)
    (hnew : p < 10000000*t^12 ∨ p^3 < 1000*t^5*q) :
    p^3 < 20000000*t^15*q := by
  have hq0 : 0 < q := by omega
  rcases hnew with h|h
  · rcases hold with h1|h1
    · have e := pow_le_pow_left₀ hp.le h1.le 2
      linarith only [mul_le_mul_of_nonneg_right e hp.le,
        mul_le_mul_of_nonneg_right hq (show 0 ≤ t^6 by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 6 ≤ (15:ℕ))) hq0.le,
        show 0 < t^15*q by positivity]
    · linarith only [mul_lt_mul_of_pos_left h1 hp,
        mul_le_mul_of_nonneg_left h.le (show 0 ≤ t^3*q by positivity)]
  · linarith only [h,mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (by decide : 5 ≤ (15:ℕ))) hq0.le,
      show 0 < t^15*q by positivity]

end GlobalCubic

namespace GlobalCubic
open AllGaps BalancedGaps FifthMoments

private theorem odd_fifth (r : ℤ) : r^5%2 = r%2 := by
  have h : r^5%2 = (r%2)^5%2 := Int.ModEq.pow 5
    (show r ≡ r%2 [ZMOD 2] from (Int.emod_emod r 2).symm)
  rw [h]
  rcases show r%2=0 ∨ r%2=1 by omega with e|e <;> rw [e] <;> decide

private theorem input_data (w x y z : ℤ) (hf : w^5+x^5+y^5+z^5=1)
    (hn : w*x*y*z ≠ 0) : Input w x y z ∧ |w+x+y+z|%2=1 := by
  have hw := odd_fifth w
  have hx := odd_fifth x
  have hy := odd_fifth y
  have hz := odd_fifth z
  have he : 2 ∣ w*x*y*z := by
    by_cases h : 2 ∣ w
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
    by_cases i : 2 ∣ x
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right i _) _) _
    by_cases j : 2 ∣ y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right j _) _
    exact dvd_mul_of_dvd_right (show 2 ∣ z by omega) _
  exact ⟨⟨hf,by rw [abs_eq_max_neg]; omega⟩,by rw [abs_eq_max_neg]; omega⟩

def NewBounds (a b c t : ℤ) : Prop :=
  let p := 2*(a-b)+t
  let q := 2*(a-c)+t
  (p < 30*t^3 ∨ p^2 < 2*t^3*q) ∧
  (p < 10000000*t^12 ∨ p^3 < 1000*t^5*q) ∧
  p^3 < 20000000*t^15*q

theorem original_bound (w x y z : ℤ) (hf : w^5+x^5+y^5+z^5=1)
    (hn : w*x*y*z ≠ 0) :
    ∃ a b c d : ℤ, Sorted w x y z a b c d ∧ Size a b c d ∧
      NewBounds a b c |w+x+y+z| := by
  obtain ⟨h,ht2⟩ := input_data w x y z hf hn
  obtain ⟨a,b,c,d,e,s,hsort,hw,hl,hold,_⟩ := all_inputs w x y z h
  refine ⟨a,b,c,d,hsort,hw.1,?_⟩
  let t := |w+x+y+z|
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  have hm := (lower_moments hab hbc hcd hd he (hw.le.trans (by omega))).1
  have ht : t=b+c-a-e*d := by
    unfold t
    unfold m at hl hm
    rw [abs_eq_max_neg]
    rcases hs with rfl|rfl <;> norm_num at hl hm <;> omega
  have ht1 : 1 ≤ t := by
    unfold m at hm
    norm_num at hm
    omega
  have eq : a^5+(e*d)^5-b^5-c^5=s := by
    unfold m at hw
    rcases he with rfl|rfl <;> linear_combination hw
  have hx := from_powers a b c (e*d) t s ht eq
  have hcn : 2*(a-c)+t ≤ 2*(b+c)-t := by
    rcases he with rfl|rfl <;> norm_num at ht <;> omega
  have ht' : t%2=1 := ht2
  have hnew := general_gap t _ _ _ s ht1 (by omega) (by omega) (by omega) (by omega)
      (by omega) hcn hs hx
  exact ⟨hold,hnew,simple_gap t _ _ ht1 (by omega) (by omega) hold hnew⟩

/-- Every positive t yields admissible odd gaps for odd t with q=p^2,
    yet these gaps are excluded for all offsets once p is large enough. -/
theorem exclude_quadratic_family (a b c d t p s : ℤ) (ht : 1 ≤ t) (ho : t%2=1)
    (hs : s=1 ∨ s= -1) (hp : 10000000*t^12 ≤ p)
    (hu : 2*(a-b)+t=p) (hv : 2*(a-c)+t=p^2) (hl : t=b+c-a-d)
    (hcd : 0 ≤ c+d) : a^5+d^5-b^5-c^5 ≠ s := by
  intro hf
  have ht12 : 1 ≤ t^12 := one_le_pow₀ ht
  have hp0 : 1 ≤ p := by omega
  have hq : p ≤ p^2 := by nlinarith
  have h := from_powers a b c d t s hl hf
  have hnew := general_gap t _ _ _ s ht ho (by omega) (by omega) (by omega)
    (by omega) (by omega) hs h
  rw [hu,hv] at hnew
  have h1 : 1000*t^5 ≤ p := by
    linarith only [ht12,hp,pow_le_pow_right₀ ht (by decide : 5 ≤ (12:ℕ))]
  linarith only [hnew.resolve_left (not_lt.mpr hp),mul_le_mul_of_nonneg_right h1 (sq_nonneg p)]

end GlobalCubic

namespace ThreeTerms

def jump (u b : ℤ) := (b+u)^5-b^5

theorem mono (u b c : ℤ) (hu : 0 < u) (hb : 0 ≤ b) (hbc : b ≤ c) :
    jump u b ≤ jump u c := by
  have h (i j : ℕ) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbc i)
    (show 0 ≤ u^j by positivity)
  unfold jump
  linarith only [h 1 4,h 2 3,h 3 2,h 4 1]

theorem small_gap (u b c d : ℤ) (hu : 1 ≤ u) (hd : 1 ≤ d)
    (hcd : d ≤ c) (hbc : c ≤ b) (hf : jump u b ≤ c^5+d^5+1) :
    6*u < c+d := by
  have hc : 1 ≤ c := by omega
  have h := mono u c b hu (by omega) hbc
  have h1 : d^5 ≤ d*c^4 := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega : 0 ≤ d) hcd 4)
      (show 0 ≤ d by omega)
    linarith only [e]
  by_contra! hn
  have h2 := mul_le_mul_of_nonneg_right hn (show 0 ≤ c^4 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show c ≤ 6*u by omega)
      (show 0 ≤ u*c^3 by positivity)
  have h4 : 1 ≤ u^5 := one_le_pow₀ hu
  unfold jump at h hf
  linarith only [hf,h,h1,h2,h3,h4,show 0 < u^2*c^3 by positivity,
    show 0 ≤ u^3*c^2 by positivity,show 0 ≤ u^4*c by positivity]

theorem compact (u b c d : ℤ) (hu : 1 ≤ u) (hd : 1 ≤ d)
    (hcd : d ≤ c) (hbc : c ≤ b) (hf : jump u b ≤ c^5+d^5+1) :
    5*u*b^4 < (c+d)^5 := by
  have hc : 1 ≤ c := by omega
  have hb : 1 ≤ b := by omega
  unfold jump at hf
  linarith only [hf,show 1 ≤ u^5 from one_le_pow₀ hu,
    show 0 < u^2*b^3 by positivity,show 0 ≤ u^3*b^2 by positivity,
    show 0 ≤ u^4*b by positivity,show 0 ≤ c^4*d by positivity,
    show 0 ≤ c^3*d^2 by positivity,show 0 ≤ c^2*d^3 by positivity,
    show 0 ≤ c*d^4 by positivity]

end ThreeTerms

namespace ThreeTerms
def diff (u b : ℕ) := (b+u)^5-b^5
def locate (u z : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | n+1, b =>
    let m := b + 2^n
    locate u z n (if diff u m + 1 < z then m else b)

def test (t u d : ℕ) : Bool :=
  if 5*u < t ∧ 2*d ≤ t+u then
    let z := (t+u-d)^5+d^5
    let m := locate u z 10 0
    decide (diff u m+1 < z ∧ z+1 < diff u (m+1))
  else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem verified : ∀ i : Fin 18, ∀ j : Fin 54,
    test 29 (i.val+1) (j.val+1) ∧ test 31 (i.val+1) (j.val+1) ∧
    test 59 (i.val+1) (j.val+1) ∧ test 61 (i.val+1) (j.val+1) ∧
    test 89 (i.val+1) (j.val+1) ∧ test 91 (i.val+1) (j.val+1) := by
  decide +kernel
end ThreeTerms

namespace ThreeTerms

private theorem cast_diff (u b : ℕ) : (diff u b : ℤ)=jump u b := by
  have h : b^5 ≤ (b+u)^5 := by gcongr; omega
  unfold diff jump
  rw [Nat.cast_sub h]
  push_cast
  rfl

theorem checked (t u d : ℕ) (ht : 5*u < t) (hd : 2*d ≤ t+u)
    (he : test t u d) :
    ∃ m : ℤ, 0 ≤ m ∧
      jump u m + 1 < ((t:ℤ)+u-d)^5+d^5 ∧
      ((t:ℤ)+u-d)^5+d^5+1 < jump u (m+1) := by
  unfold test at he
  rw [if_pos ⟨ht,hd⟩] at he
  dsimp only at he
  have h := of_decide_eq_true he
  let m := locate u ((t+u-d)^5+d^5) 10 0
  have h1 : (diff u m : ℤ)+1 < ((t+u-d:ℕ):ℤ)^5+(d:ℤ)^5 := by exact_mod_cast h.1
  have h2 : ((t+u-d:ℕ):ℤ)^5+(d:ℤ)^5+1 < (diff u (m+1) : ℤ) := by exact_mod_cast h.2
  rw [cast_diff,Nat.cast_sub (show d ≤ t+u by omega)] at h1 h2
  push_cast at h1 h2
  exact ⟨m,by positivity,h1,h2⟩

theorem no_small (u b c d t : ℤ) (hu : 1 ≤ u) (hd : 1 ≤ d)
    (hcd : d ≤ c) (hbc : c ≤ b) (ht : t=c+d-u)
    (hlist : t=29 ∨ t=31 ∨ t=59 ∨ t=61 ∨ t=89 ∨ t=91)
    (hf : |jump u b-c^5-d^5| ≤ 1) : False := by
  rw [abs_le] at hf
  have h := small_gap u b c d hu hd hcd hbc (by linarith)
  let i : Fin 18 := ⟨u.toNat-1,by omega⟩
  let j : Fin 54 := ⟨d.toNat-1,by omega⟩
  have hi : i.val+1=u.toNat := by unfold i; simp only; omega
  have hj : j.val+1=d.toNat := by unfold j; simp only; omega
  have hv := verified i j
  rw [hi,hj] at hv
  have hb : test t.toNat u.toNat d.toNat := by
    rcases hlist with e|e|e|e|e|e <;> rw [e] <;> tauto
  obtain ⟨m,hm,h1,h2⟩ := checked _ _ _ (by omega) (by omega) hb
  rw [show (t.toNat:ℤ)+u.toNat-d.toNat=c by omega,
    show (u.toNat:ℤ)=u by omega,show (d.toNat:ℤ)=d by omega] at h1 h2
  rcases le_or_gt b m with l|l
  · have h3 := mono u b m hu (by omega) l
    linarith
  · have h3 := mono u (m+1) b hu (by omega) (by omega)
    linarith

theorem signed_bound (a b c d : ℤ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcd : d ≤ c) (hbc : c ≤ b) (hf : |a^5-b^5-c^5-d^5|=1) :
    119 ≤ b+c+d-a ∧ 5*(a-b)<b+c+d-a ∧ 5*(a-b)*b^4 < (c+d)^5 := by
  have hc : 1 ≤ c := by omega
  have hab : b < a := by
    by_contra! hn
    have h1 := pow_le_pow_left₀ (show 0 ≤ a by omega) hn 5
    have h2 : 1 ≤ c^5 := one_le_pow₀ hc
    have h3 : 1 ≤ d^5 := one_le_pow₀ hd
    rw [abs_eq_max_neg] at hf
    omega
  have he : |jump (a-b) b-c^5-d^5| ≤ 1 := by
    unfold jump
    rw [show b+(a-b)=a by ring,hf]
  have hu : 1 ≤ a-b := by omega
  have h := small_gap (a-b) b c d hu hd hcd hbc (by rw [abs_le] at he; linarith)
  refine ⟨?_,by omega,compact (a-b) b c d hu hd hcd hbc (by rw [abs_le] at he; linarith)⟩
  by_contra! ht
  have h1 := BalancedGaps.fifth_mod30 a
  have h2 := BalancedGaps.fifth_mod30 b
  have h3 := BalancedGaps.fifth_mod30 c
  have h4 := BalancedGaps.fifth_mod30 d
  rw [abs_eq_max_neg] at hf
  exact no_small (a-b) b c d (b+c+d-a) hu hd hcd hbc (by omega) (by omega) he

end ThreeTerms

namespace ThreeTerms

theorem unsorted (a b c d : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : |a^5-b^5-c^5-d^5|=1) : 119 ≤ b+c+d-a := by
  have h (x y z : ℤ) (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
      (hs : x+y+z=b+c+d) (hp : a^5-x^5-y^5-z^5=a^5-b^5-c^5-d^5) :
      119 ≤ b+c+d-a := by
    rw [← hs]
    exact (signed_bound a x y z ha hz hzy hyx (hp.symm ▸ hf)).1
  by_cases h0 : d ≤ c ∧ c ≤ b
  · exact h b c d hd (by omega) (by omega) (by ring) (by ring)
  by_cases h1 : c ≤ d ∧ d ≤ b
  · exact h b d c hc (by omega) (by omega) (by ring) (by ring)
  by_cases h2 : d ≤ b ∧ b ≤ c
  · exact h c b d hd (by omega) (by omega) (by ring) (by ring)
  by_cases h3 : b ≤ d ∧ d ≤ c
  · exact h c d b hb (by omega) (by omega) (by ring) (by ring)
  by_cases h4 : c ≤ b ∧ b ≤ d
  · exact h d b c hc (by omega) (by omega) (by ring) (by ring)
  exact h d c b hb (by omega) (by omega) (by ring) (by ring)

set_option maxHeartbeats 2000000 in
theorem negative_product (w x y z : ℤ) (hf : w^5+x^5+y^5+z^5=1)
    (hprod : w*x*y*z < 0) : 119 ≤ |w+x+y+z| := by
  have hn := hprod.ne
  simp only [ne_eq,mul_eq_zero,not_or] at hn
  obtain ⟨⟨⟨hw,hx⟩,hy⟩,hz⟩ := hn
  rcases lt_or_gt_of_ne hw with w1|w1 <;> rcases lt_or_gt_of_ne hx with x1|x1 <;>
    rcases lt_or_gt_of_ne hy with y1|y1 <;> rcases lt_or_gt_of_ne hz with z1|z1
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · have H := unsorted z (-w) (-x) (-y) (by omega) (by omega) (by omega) (by omega)
      (by rw [show z^5-(-w)^5-(-x)^5-(-y)^5=1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · have H := unsorted y (-w) (-x) (-z) (by omega) (by omega) (by omega) (by omega)
      (by rw [show y^5-(-w)^5-(-x)^5-(-z)^5=1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · have H := unsorted x (-w) (-y) (-z) (by omega) (by omega) (by omega) (by omega)
      (by rw [show x^5-(-w)^5-(-y)^5-(-z)^5=1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · have H := unsorted (-w) x y z (by omega) (by omega) (by omega) (by omega)
      (by rw [show (-w)^5-x^5-y^5-z^5= -1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · have H := unsorted w (-x) (-y) (-z) (by omega) (by omega) (by omega) (by omega)
      (by rw [show w^5-(-x)^5-(-y)^5-(-z)^5=1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · have H := unsorted (-x) w y z (by omega) (by omega) (by omega) (by omega)
      (by rw [show (-x)^5-w^5-y^5-z^5= -1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
  · have H := unsorted (-y) w x z (by omega) (by omega) (by omega) (by omega)
      (by rw [show (-y)^5-w^5-x^5-z^5= -1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · have H := unsorted (-z) w x y (by omega) (by omega) (by omega) (by omega)
      (by rw [show (-z)^5-w^5-x^5-y^5= -1 by linarith only [hf]]; norm_num)
    rw [abs_eq_max_neg]
    omega
  · exfalso; simp only [mul_neg_iff,mul_pos_iff] at hprod; omega
end ThreeTerms

#print axioms GlobalCubic.obstruction
#print axioms GlobalCubic.general_gap
#print axioms GlobalCubic.simple_gap
#print axioms GlobalCubic.original_bound
#print axioms GlobalCubic.exclude_quadratic_family
#print axioms ThreeTerms.verified
#print axioms ThreeTerms.signed_bound
#print axioms ThreeTerms.negative_product
