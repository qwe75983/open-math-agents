import Mathlib


/-!
# Cubic gap for four nonzero signed fifth powers in the branch with linear sum one

The principal statement is CubicGap.original_bound. The file contains the
previous local normalization, quadratic gap and scale bounds that it needs.
No assertion of nonexistence for the full problem or this branch is made.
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

end FifthSplit

namespace CubicGap
open BalancedGaps

def step (p q n : ℤ) := 4*p*(4*p*q-n)-5*q
def indexGap (p q n : ℤ) := 80*(step p q n)^2-147*Delta p q n-1050

def residual (S G T : ℤ) :=
  S*(96000*G^2+22000*G*T+10950000*G+1000*T^2+75000*T) -
  4096*G^3-768*G^2*T-688400*G^2-48*G*T^2-29800*G*T+49035000*G-
  T^3-150*T^2-5625*T

def tailPoly (G T : ℤ) :=
  602112*G^3+112896*G^2*T+108603600*G^2+7056*G*T^2+4204200*G*T-
  7221375000*G+147*T^3+23100*T^2+984375*T+5906250

def numerator (A S G T : ℤ) :=
  S*(500000000*A^2+34750000*A*T+112500000*A-3570000*G*T-1546650000*G-
    145000*T^2-11775000*T-67500000) + 168000000*A^2*G + tailPoly G T

set_option maxHeartbeats 2000000 in
theorem identities (p q n : ℤ) (he : R p q n=0) :
    let A := p^2
    let B := q^2
    let S := A+B
    let G := (4*p*q-n)^2
    let T := Delta p q n
    250000*T*S^2 = residual S G T ∧
    250000*indexGap p q n*B*S = numerator A S G T ∧
    100*step p q n*q=500*A+84*G-T-75 := by
  dsimp only
  unfold R at he
  dsimp only at he
  unfold indexGap numerator tailPoly residual step Delta
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (-1000000*(4*p*q-n)^2)*he
  · linear_combination (147000000*(4*p*q-n)^2)*he
  · ring

end CubicGap

namespace CubicGap

theorem sizeT (S G T : ℤ) (hs : 1000 ≤ S) (hg : 1 ≤ G)
    (hl : 64*G ≤ S) (ht : 0 ≤ T) (htg : T ≤ G)
    (hid : 250000*T*S^2=residual S G T) :
    G^2 ≤ 3*T*S ∧ 2*T*S ≤ G^2+100*G := by
  have g1 : 0 ≤ G := by omega
  have s1 : 0 < S := by omega
  have h2 := pow_le_pow_left₀ ht htg 2
  have h3 := pow_le_pow_left₀ ht htg 3
  have h4 := mul_le_mul_of_nonneg_left htg g1
  have h5 := mul_le_mul_of_nonneg_left htg (sq_nonneg G)
  have h6 := mul_le_mul_of_nonneg_left h2 g1
  have h7 := mul_le_mul_of_nonneg_left hl (sq_nonneg G)
  have h8 := mul_le_mul_of_nonneg_left hs (sq_nonneg G)
  have h9 := mul_le_mul_of_nonneg_left hs g1
  have h10 := mul_le_mul_of_nonneg_left hg g1
  have up : 96000*G^2+22000*G*T+10950000*G+1000*T^2+75000*T ≤
      119000*G^2+11025000*G := by linarith only [h2,h4,htg]
  unfold residual at hid
  constructor
  · apply le_of_mul_le_mul_right _ s1
    linarith only [hid,h2,h3,h4,h5,h6,h7,h8,h10,htg,g1,sq_nonneg G,
      show 0 ≤ S*G*T by positivity, show 0 ≤ S*T^2 by positivity,
      show 0 ≤ S*T by positivity,show 0 ≤ S*G by positivity]
  · apply le_of_mul_le_mul_right _ s1
    linarith only [hid,mul_le_mul_of_nonneg_left up s1.le,h9,g1,ht,
      show 0 ≤ S*G^2 by positivity, show 0 ≤ G^3 by positivity,
      show 0 ≤ G^2*T by positivity, sq_nonneg G, show 0 ≤ G*T^2 by positivity,
      show 0 ≤ G*T by positivity,show 0 ≤ T^3 by positivity,sq_nonneg T]

theorem tail_size (G T : ℤ) (hg : 1 ≤ G) (ht : 0 ≤ T) (htg : T ≤ G) :
    -7221375000*G ≤ tailPoly G T ∧
    tailPoly G T ≤ 750000*G^3+115000000*G^2 := by
  have g1 : 0 ≤ G := by omega
  have h2 := pow_le_pow_left₀ ht htg 2
  have h3 := pow_le_pow_left₀ ht htg 3
  unfold tailPoly
  constructor
  · linarith only [ht,sq_nonneg T,sq_nonneg G,show 0 ≤ G^3 by positivity,
      show 0 ≤ G^2*T by positivity,show 0 ≤ G*T^2 by positivity,
      show 0 ≤ G*T by positivity,show 0 ≤ T^3 by positivity]
  · linarith only [hg,htg,h2,h3,mul_le_mul_of_nonneg_left htg g1,
      mul_le_mul_of_nonneg_left htg (sq_nonneg G),mul_le_mul_of_nonneg_left h2 g1,
      sq_nonneg G,show 0 ≤ G^3 by positivity]

theorem sizeIndex (A B S G T I : ℤ) (ha : 121 ≤ A) (hs : 10000 ≤ S) (hsa : 100*A^2 ≤ S)
    (hg : 49*A ≤ G) (hl : 64*G ≤ S) (ht : 0 ≤ T) (htg : T ≤ G)
    (hts : G^2 ≤ 3*T*S) (hI : 250000*I*B*S=numerator A S G T) :
    -(16*T+6200)*G ≤ I*B ∧ I*B ≤ 2000*A^2 := by
  have hg' : 1 ≤ G := by omega
  have hs' : 0 < S := by omega
  obtain ⟨h1,h2⟩ := tail_size G T hg' ht htg
  have h3 := mul_le_mul_of_nonneg_right hs (show 0 ≤ G by omega)
  have h4 := mul_le_mul_of_nonneg_right htg ht
  have h5 := mul_le_mul_of_nonneg_right hg ht
  have h6 := mul_le_mul_of_nonneg_right hts (show 0 ≤ G by omega)
  have h7 := mul_le_mul_of_nonneg_right hsa (show 0 ≤ G by omega)
  have h8 := mul_le_mul_of_nonneg_right hl (show 0 ≤ G by omega)
  have h9 : 0 ≤ A*T := by positivity
  have h10 : 0 ≤ G*T := by positivity
  unfold numerator at hI
  constructor
  · have hbase : 0 ≤ 500000000*A^2+34750000*A*T+112500000*A-
        3570000*G*T-1546650000*G-145000*T^2-11775000*T-67500000+
        250000*(16*T+6200)*G-800000*G := by
      linarith only [h4,h9,h10,ha,hg,sq_nonneg A,htg,
        mul_le_mul_of_nonneg_right (show 100 ≤ G by omega) ht]
    apply le_of_mul_le_mul_right _ hs'
    linarith only [hI,h1,h3,hg',mul_nonneg hs'.le hbase,show 0 ≤ A^2*G by positivity]
  · have hbase : 34750000*A*T+112500000*A-3570000*G*T-1546650000*G-
        145000*T^2-11775000*T-67500000 ≤ -2300000*G*T-10000000*G := by
      linarith only [hg,h5,ht,h10,hg',sq_nonneg T]
    apply le_of_mul_le_mul_right _ hs'
    linarith only [hI,h2,h6,h7,h8,mul_le_mul_of_nonneg_left hbase hs'.le,
      show 0 ≤ S*G*T by positivity,show 0 ≤ S*G by positivity]

end CubicGap

namespace CubicGap
open BalancedGaps

private theorem odd8 (z : ℤ) (hz : z%2=1) : z^2%8=1 := by
  have hh : z^2 % 8 = (z%8)^2 % 8 :=
    Int.ModEq.pow 2 (show z ≡ z % 8 [ZMOD 8] from (Int.emod_emod z 8).symm)
  rw [hh]
  have hi : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases hi with h|h|h|h <;> rw [h] <;> norm_num

theorem odd_data (p q n : ℤ) (hp : p%2=1) (hq : q%2=1) (hn : n%2=1) :
    (step p q n)%2=1 ∧ Delta p q n % 32 = 1 := by
  have hg : (4*p*q-n)%2=1 := by rw [mul_assoc]; omega
  have h1 := odd8 p hp
  have h2 := odd8 q hq
  have h3 := odd8 n hn
  have h4 := odd8 _ hg
  have h5 : p*q*n%2=1 := by rw [Int.mul_emod,Int.mul_emod p q,hp,hq,hn]; norm_num
  have e : Delta p q n = 500*(p^2+q^2)-400*(p*q*n)+100*n^2-16*(4*p*q-n)^2-75 := by
    unfold Delta; ring
  constructor
  · unfold step
    rw [mul_assoc 4 p (4*p*q-n)]
    omega
  · omega

private theorem residue (k : ℤ) :
    (80*k^2-1050)%21=0 ∨ (80*k^2-1050)%21=17 ∨ (80*k^2-1050)%21=5 ∨ (80*k^2-1050)%21=6 ∨ (80*k^2-1050)%21=20 ∨ (80*k^2-1050)%21=3 ∨ (80*k^2-1050)%21=14 ∨ (80*k^2-1050)%21=12 := by
  have hh : (80*k^2-1050)%21 = (80*(k%21)^2-1050)%21 :=
    Int.ModEq.sub (Int.ModEq.mul (Int.ModEq.refl 80)
      (Int.ModEq.pow 2 (show k ≡ k%21 [ZMOD 21] from (Int.emod_emod k 21).symm))) (Int.ModEq.refl 1050)
  simp only [hh]
  have lo := Int.emod_nonneg k (by decide : (21 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 21)
  interval_cases k%21 <;> decide

set_option maxHeartbeats 800000 in
theorem discrete (k T I : ℤ) (hk : k%2=1) (ht : T%32=1)
    (hi : I=80*k^2-147*T-1050) (hl : -160 ≤ I) (hu : I ≤ 20) (hp : 0 < k) :
    (I= -93 ∨ I=3) ∧ 51 ≤ k := by
  have ho := odd8 k hk
  have h32 : I%32=3 := by omega
  have h21 : I%21=(80*k^2-1050)%21 := by omega
  have hres := residue k
  have hh : I= -93 ∨ I=3 := by omega
  refine ⟨hh,?_⟩
  by_contra! hn
  have hrem : (80*k^2-1050)%147=54 ∨ (80*k^2-1050)%147=3 := by omega
  clear * - hn hp hrem
  interval_cases k <;> norm_num at hrem

end CubicGap

namespace CubicGap

theorem restrictT (A B S G T : ℤ) (ha : 121 ≤ A) (hb : 0 < B)
    (hs : B ≤ S) (hg : 0 ≤ G) (hscale : 9*G*A ≤ 16*B)
    (hsmall : B ≤ A^3) (hbound : 2*T*S ≤ G^2+100*G) :
    T ≤ 2*A := by
  have h1 := pow_le_pow_left₀ (show 0 ≤ 9*G*A by positivity) hscale 2
  have h2 := mul_le_mul_of_nonneg_left hsmall hb.le
  have h3 : 81*G^2 ≤ 256*B*A := by
    apply le_of_mul_le_mul_right _ (show 0 < A^2 by positivity)
    linarith only [h1,h2]
  have h4 : 100*G ≤ 2*B := by
    nlinarith only [mul_le_mul_of_nonneg_left ha hg,hscale,hb]
  apply le_of_mul_le_mul_right _ (show 0 < S by omega)
  linarith only [h3,h4,hbound,mul_le_mul_of_nonneg_right hs (show 0 ≤ A by omega),
    mul_le_mul_of_nonneg_right ha hb.le,hb]

theorem restrictI (A B G T I : ℤ) (ha : 121 ≤ A) (hb : 0 < B)
    (hg : 0 ≤ G) (hscale : 9*G*A ≤ 16*B)
    (ht : T ≤ 2*A) (hl : -(16*T+6200)*G ≤ I*B) :
    -160 ≤ I ∧ (900 ≤ A → -90 ≤ I) := by
  have h1 : -(32*A+6200)*G ≤ I*B := by
    linarith only [hl,mul_le_mul_of_nonneg_right ht hg]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ A by omega)
  have h3 := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 32*A+6200 by omega)
  have h4 : 0 < B*A := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ h4
    linarith only [h2,h3,mul_le_mul_of_nonneg_right ha hb.le,hb]
  · intro he
    apply le_of_mul_le_mul_right _ h4
    linarith only [h2,h3,mul_le_mul_of_nonneg_right he hb.le,hb]

theorem conflict (p q A B G T I k : ℤ) (_hp : 3 ≤ p) (ea : A=p^2) (eb : B=q^2)
    (hq : 10*A < q) (hsmall : q ≤ p^3) (ha : 121 ≤ A) (hg : 0 ≤ G)
    (hscale : 9*G*A ≤ 16*B) (ht : 0 ≤ T) (htg : T ≤ G)
    (hl : -160 ≤ I) (hbig : 900 ≤ A → -90 ≤ I) (hu : I*B ≤ 2000*A^2)
    (hk : 100*k*q=500*A+84*G-T-75) (hkodd : k%2=1) (htodd : T%32=1)
    (ei : I=80*k^2-147*T-1050) : False := by
  have hq' : 0 < q := by omega
  have hb : 0 < B := by rw [eb]; positivity
  have h20 : I ≤ 20 := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [hu,eb,pow_le_pow_left₀ (show 0 ≤ 10*A by omega) hq.le 2]
  have hkp : 0 < k := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonpos_of_nonneg hn hq'.le,hk,ha,hg,htg]
  obtain ⟨hi,hk51⟩ := discrete k T I hkodd htodd ei hl h20 hkp
  have h30 : 30*A < q := by
    by_contra! hn
    have hga : 9*G ≤ 480*q := by
      apply le_of_mul_le_mul_right _ (show 0 < A by omega)
      linarith only [hscale,eb,mul_le_mul_of_nonneg_left hn hq'.le]
    linarith only [hk,hga,mul_le_mul_of_nonneg_right hk51 hq'.le,ht,hq,hq']
  have hp30 : 30 < p := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg p)
    linarith only [h30,hsmall,ea]
  rcases hi with hi|hi
  · have h := hbig (by nlinarith only [hp30,ea])
    omega
  · rw [hi] at hu
    nlinarith only [hu,eb,pow_le_pow_left₀ (show 0 ≤ 30*A by omega) h30.le 2,
      show 0 < A^2 by positivity]

end CubicGap

namespace CubicGap
open BalancedGaps FifthSplit FifthPairs

set_option maxHeartbeats 1000000 in
theorem cubic_gap (p q n : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (op : p%2=1) (oq : q%2=1) (on' : n%2=1)
    (he : R p q n = 0) : p^3 < q := by
  have quad := quadratic_gap p q n hp hq hn op oq on' he
  by_contra! hsmall
  have hp11 : 11 ≤ p := by
    by_contra! h
    linarith only [quad,hsmall,mul_le_mul_of_nonneg_right (show p ≤ 10 by omega) (sq_nonneg p)]
  let A := p^2
  let B := q^2
  let S := A+B
  let g := 4*p*q-n
  let G := g^2
  let T := Delta p q n
  let I := indexGap p q n
  have ha : 121 ≤ A := by unfold A; nlinarith only [hp11]
  have hq0 : 0 < q := by omega
  have hb : 0 < B := by unfold B; positivity
  have hs : B ≤ S := by unfold S; omega
  have hsa : 100*A^2 ≤ S := by
    unfold S B
    nlinarith only [ha,pow_le_pow_left₀ (show 0 ≤ 10*A by omega) quad.le 2]
  have hs1 : 10000 ≤ S := by nlinarith only [hsa,ha]
  obtain ⟨hg,hl,hgs⟩ := basic_bounds p q n g S hp hq hn rfl rfl he
  obtain ⟨h4,_,h10,h32⟩ := BalancedGaps.bootstrap p q n g hp hq hn rfl hg hl
  have hi := lower_gn p q n g S hp hq hn rfl rfl he h4
  obtain ⟨hpg,hgq⟩ := scaled_g p q n g S hp quad rfl rfl hg hi hl h4
  have hG : 49*A ≤ G := by
    unfold G A
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 7*p by omega) hpg.le 2]
  have hscale : 9*G*A ≤ 16*B := by
    unfold G A B
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 3*g*p by positivity) hgq 2]
  have h64 : 64*G ≤ S := by
    nlinarith only [hscale,hs,mul_le_mul_of_nonneg_left ha (show 0 ≤ G by omega),
      show 0 ≤ G by omega]
  have ht : 0 ≤ T := (BalancedGaps.positive p q n g S (by omega) hg hgs
    (by omega) (certificate p q n he)).le
  have htg : T ≤ G := by
    have hk : 2401*n^2 ≤ K n g S := by
      have hx' : 49*n ≤ 50*n-4*g := by omega
      unfold K
      nlinarith only [hs1,pow_le_pow_left₀ (show 0 ≤ 49*n by omega) hx' 2]
    have hcert : T*K n g S=E n g := certificate p q n he
    have hh : E n g ≤ G*(2401*n^2) := by
      have hn' : 700 ≤ n := by omega
      have hm := mul_le_mul (show 70 ≤ g by omega) hn' (by decide : (0:ℤ) ≤ 700) hg.le
      have hge : 10000 ≤ g*n := by linarith only [hm]
      unfold E G
      linarith only [mul_le_mul_of_nonneg_right hge (show 0 ≤ g*n by positivity),
        mul_le_mul_of_nonneg_right h10 (show 0 ≤ g^2*n by positivity),
        hge,sq_nonneg g,show 0 ≤ g^4 by positivity]
    apply le_of_mul_le_mul_right _ (show 0 < K n g S by unfold K; positivity)
    linarith only [hcert,hh,mul_le_mul_of_nonneg_left hk (show 0 ≤ G by omega)]
  obtain ⟨hid,hiI,hk⟩ := identities p q n he
  obtain ⟨hts,hts'⟩ := sizeT S G T (by omega) (by omega) h64 ht htg hid
  obtain ⟨hlo,hup⟩ := sizeIndex A B S G T I ha hs1 hsa hG h64 ht htg hts hiI
  have hsmall' : B ≤ A^3 := by
    unfold B A
    nlinarith only [pow_le_pow_left₀ hq0.le hsmall 2]
  have hT := restrictT A B S G T ha hb hs (by omega) hscale hsmall' hts'
  have hI := restrictI A B G T I ha hb (by omega) hscale hT hlo
  have ho := odd_data p q n op oq on'
  exact conflict p q A B G T I (step p q n) hp rfl rfl quad hsmall ha (by omega)
    hscale ht htg hI.1 hI.2 hup hk ho.1 ho.2 rfl

end CubicGap

namespace CubicGap
open BalancedGaps FifthSplit

theorem sorted_bound (a b c d : ℤ) (hd : 1 ≤ d) (hab : b < a) (hbc : c ≤ b)
    (hl : a+d+1=b+c) (hf : a^5+d^5+1=b^5+c^5) :
    let p := 2*(a-b)+1
    let q := 2*(a-c)+1
    10*p^2 < q ∧ p^3 < q ∧ p*q < a ∧ p^4 < a := by
  let p := 2*(a-b)+1
  let q := 2*(a-c)+1
  let n := 2*(b+c)-1
  let g := 4*p*q-n
  have hp : 3 ≤ p := by unfold p; omega
  have hq : p ≤ q := by unfold p q; omega
  have hn : p+q+5 ≤ n := by unfold p q n; omega
  have hr : R p q n = 0 := transform a b c d hl hf
  have h2 := quadratic_gap p q n hp hq hn (by unfold p; omega) (by unfold q; omega)
    (by unfold n; omega) hr
  have h3 := cubic_gap p q n hp hq hn (by unfold p; omega) (by unfold q; omega)
    (by unfold n; omega) hr
  obtain ⟨hg,hgn,_⟩ := basic_bounds p q n g _ hp hq hn rfl rfl hr
  have hpq := (BalancedGaps.bootstrap p q n g hp hq hn rfl hg hgn).2.1
  have hgq : g ≤ q := by linarith only [hpq,mul_le_mul_of_nonneg_left hp hg.le]
  have h4 : p*q < a := by
    have eq : 4*a=n+p+q-1 := by unfold n p q; ring
    have eg : g=4*p*q-n := rfl
    linarith only [eq,eg,hgq,hp]
  exact ⟨h2,h3,h4,by
    change p^4 < a
    linarith only [h4,mul_lt_mul_of_pos_left h3 (show 0 < p by omega)]⟩

theorem original_bound (w x y z : ℤ) (hf : w^5+x^5+y^5+z^5=1)
    (hs : w+x+y+z=1) (hn : w*x*y*z ≠ 0) :
    ∃ a b c d : ℤ, Sorted w x y z a b c d ∧ Size a b c d ∧
      a+d+1=b+c ∧ a^5+d^5+1=b^5+c^5 ∧
      10*(2*(a-b)+1)^2 < 2*(a-c)+1 ∧
      (2*(a-b)+1)^3 < 2*(a-c)+1 ∧
      (2*(a-b)+1)*(2*(a-c)+1) < a ∧ (2*(a-b)+1)^4 < a := by
  have hp : 1 < |w*x*y*z| := by
    have evenProd : 2 ∣ w*x*y*z := by
      by_cases h : 2 ∣ w
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
      by_cases i : 2 ∣ x
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right i _) _) _
      by_cases j : 2 ∣ y
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right j _) _
      exact dvd_mul_of_dvd_right (show 2 ∣ z by omega) _
    rw [abs_eq_max_neg]
    omega
  obtain ⟨a,b,c,d,e,s,sort,can,_,h⟩ := original_constraint w x y z ⟨hf,hp⟩
  rcases h with h|⟨_,he,hsg,hl,_⟩
  · rw [hs] at h
    norm_num at h
  subst e s
  obtain ⟨sz,_,_,h5⟩ := can
  unfold FifthMoments.m at h5
  have h5' : a^5+d^5+1=b^5+c^5 := by linarith only [h5]
  exact ⟨a,b,c,d,sort,sz,hl,h5',sorted_bound a b c d sz.1 sz.2.2.2 sz.2.2.1 hl h5'⟩

end CubicGap

#print axioms CubicGap.identities
#print axioms CubicGap.sizeT
#print axioms CubicGap.sizeIndex
#print axioms CubicGap.discrete
#print axioms CubicGap.conflict
#print axioms CubicGap.cubic_gap
#print axioms CubicGap.sorted_bound
#print axioms CubicGap.original_bound



/-!
A complete exclusion for pair sums -1 and 2 on the slice where both
the sum and the sum of fifth powers equal 1. The unrestricted four-term
problem is not settled by this result.
-/
open scoped NumberTheorySymbols
namespace BalancedPell
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def State (p t : ℤ) : Prop :=
  (p%69564=17 ∧ t%69564=6) ∨
  (p%69564=577 ∧ t%69564=204) ∨
  (p%69564=39781 ∧ t%69564=26724) ∨
  (p%69564=33049 ∧ t%69564=60792) ∨
  (p%69564=24073 ∧ t%69564=4284) ∨
  (p%69564=12853 ∧ t%69564=204)

theorem step_state {p t : ℤ} (hs : State p t) : State (2*p^2-1) (2*p*t) := by
  have h : (2*p^2-1)%69564 = (2*(p%69564)^2-1)%69564 := by
    have hc : p ≡ p%69564 [ZMOD 69564] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl (2:ℤ)).mul (hc.pow 2)).sub (Int.ModEq.refl _)
  have h' : (2*p*t)%69564 = (2*(p%69564)*(t%69564))%69564 := by
    have hc : p ≡ p%69564 [ZMOD 69564] := by simp [Int.ModEq]
    have hd : t ≡ t%69564 [ZMOD 69564] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl (2:ℤ)).mul hc).mul hd
  unfold State at *
  rw [h,h']
  rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rw [h1,h2] <;> decide +kernel

theorem tab1023 {p t L : ℤ} (hs : State p t) (hl : 0 < L)
    (he : L = 16*t+p ∨ L = 16*t-p) : J(1023 | L.toNat) = -1 := by
  have ho : Odd L.toNat := by rw [Nat.odd_iff]; unfold State at hs; omega
  rw [jacobiSym.mod_right _ ho]
  change J(1023 | L.toNat % 4092) = -1
  have hu : L.toNat % 4092 = 113 ∨
      L.toNat % 4092 = 79 ∨
      L.toNat % 4092 = 3841 ∨
      L.toNat % 4092 = 2687 ∨
      L.toNat % 4092 = 877 ∨
      L.toNat % 4092 = 3155 ∨
      L.toNat % 4092 = 3181 ∨
      L.toNat % 4092 = 2555 ∨
      L.toNat % 4092 = 2593 ∨
      L.toNat % 4092 = 3551 := by
    unfold State at hs
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hu with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem tab561 {p t L : ℤ} (hs : State p t) (hl : 0 < L)
    (he : L = 5*t+p ∨ L = 5*t-p) : J(561 | L.toNat) = -1 := by
  have ho : Odd L.toNat := by rw [Nat.odd_iff]; unfold State at hs; omega
  rw [jacobiSym.mod_right _ ho]
  change J(561 | L.toNat % 2244) = -1
  have hu : L.toNat % 2244 = 47 ∨
      L.toNat % 2244 = 13 ∨
      L.toNat % 2244 = 1597 ∨
      L.toNat % 2244 = 443 ∨
      L.toNat % 2244 = 613 ∨
      L.toNat % 2244 = 1835 ∨
      L.toNat % 2244 = 409 ∨
      L.toNat % 2244 = 1631 := by
    unfold State at hs
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hu with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-33)
    (hj : J(m*33 | L.toNat) = -1)
    (hr : L ≡ p*x^2 [ZMOD a] ∨ L ≡ -(p*x^2) [ZMOD a]) : False := by
  have ha' : (a.toNat:ℤ) = a := by omega
  have hp' : (p.toNat:ℤ) = p := by omega
  have hl' : (L.toNat:ℤ) = L := by omega
  have ha4' : a.toNat%4=1 := by omega
  have hp4' : p.toNat%4=1 := by omega
  have hw : J(p | a.toNat) = 1 := by
    have H := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd p.toNat by rw [Nat.odd_iff]; omega) ha4'
    rw [hp',ha'] at H
    rw [H, ← neg_one hp4']
    apply jacobiSym.mod_left'
    rw [hp']
    exact Int.modEq_iff_dvd.mpr ⟨-2*p, by rw [hpa]; ring⟩
  have hlw := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd L.toNat by rw [Nat.odd_iff]; omega) ha4'
  rw [hl',ha'] at hlw
  have hpos : 0 ≤ J(a | L.toNat) := by
    rw [← hlw]
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = p*x^2 % (a.toNat:ℤ) by rw [ha']; exact h),
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = -(p*x^2) % (a.toNat:ℤ) by rw [ha']; exact h),
        ← neg_one_mul, jacobiSym.mul_left,neg_one ha4',one_mul,
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
  have hh : J(33 | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

theorem jacobi_block (p t a e x : ℤ) (hp : 0<p) (ht : 0<t)
    (hu : p^2 - 8*t^2=1) (hs : State p t) (ha : a=2*p^2-1)
    (he : e=1 ∨ e= -1)
    (hx : x^2+1 ≡ e*32*p*t [ZMOD a] ∨ 2*(x^2+1) ≡ e*20*p*t [ZMOD a]) : False := by
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hp4 : p%4=1 := by unfold State at hs; omega
  have ht2 : t%2=0 := by unfold State at hs; omega
  have ha' : a=16*t^2+1 := by linarith
  have ha4 : a%4=1 := by omega
  have hap : 0<a := by nlinarith
  have hp5 : p < 5*t := by nlinarith
  rcases hx with hx|hx
  · let L := 16*t-e*p
    have hl : L=16*t+p ∨ L=16*t-p := by
      unfold L; rcases he with rfl|rfl <;> simp
    have hpos : 0<L := by omega
    apply no_residue a p L 31 x hap hp hpos ha4 hp4 (by omega) ha
    · refine ⟨2*(16*t+e*p),?_⟩
      unfold L
      linear_combination 31*ha + 64*hu + 2*p^2*he2
    · exact tab1023 hs hpos hl
    have h : L ≡ e*(p*x^2) [ZMOD a] := by
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hx
      apply Int.modEq_iff_dvd.mpr
      refine ⟨16*t-e*p*k, ?_⟩
      unfold L
      linear_combination -e*p*hk - 16*t*ha + 32*p^2*t*he2
    rcases he with rfl|rfl
    · left; simpa using h
    · right; simpa using h
  · let L := 5*t-e*p
    have hl : L=5*t+p ∨ L=5*t-p := by
      unfold L; rcases he with rfl|rfl <;> simp
    have hpos : 0<L := by omega
    apply no_residue a p L 17 x hap hp hpos ha4 hp4 (by omega) ha
    · refine ⟨16*(5*t+e*p),?_⟩
      unfold L
      linear_combination 17*ha + 50*hu + 16*p^2*he2
    · exact tab561 hs hpos hl
    have h : L ≡ e*(p*x^2) [ZMOD a] := by
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hx
      have hh : 2*(e*(p*x^2)-L) = a*(10*t-e*p*k) := by
        unfold L
        linear_combination -e*p*hk - 10*t*ha + 20*p^2*t*he2
      apply Int.modEq_iff_dvd.mpr
      refine ⟨p^2*(10*t-e*p*k)-(e*(p*x^2)-L),?_⟩
      linear_combination p^2*hh + (e*(p*x^2)-L)*ha
    rcases he with rfl|rfl
    · left; simpa using h
    · right; simpa using h
#print axioms jacobi_block

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+2*b*z.2, b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=1 ∧ y=2) ∨ (x=5 ∧ y=4)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 2*Y^2-X^2=7) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 3 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 5
  · have hb : X ≤ 6 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      interval_cases Y <;> interval_cases X <;> decide
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 3*X-4*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 4*Y-3*X by omega) (show 0 ≤ 4*Y+3*X by omega)]
  have hv : 0 < 3*Y-2*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 2*X-3*Y by omega) (show 0 ≤ 2*X+3*Y by omega)]
  have hv' : 3*Y-2*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (3*X-4*Y) (3*Y-2*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-2*b^2=1) :
    run a b x y (2*n) = run (2*a^2-1) (2*a*b) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, run,run,ih,run]
    dsimp
    congr 1
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).1 * hn
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).2 * hn

theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-2*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*2*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*b*x [ZMOD a] := by
  induction n with
  | zero =>
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
  | succ n ih =>
    obtain ⟨e,he,hx,hy⟩ := ih
    let z := run a b x y (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, run, run]
    refine ⟨-e,by omega,?_,?_⟩
    · apply Int.ModEq.trans (b := -z.1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.1-4*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-2*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg
#print axioms reduce_pell
#print axioms twice
#print axioms odd_step

theorem higher (x y X Y w z : ℤ) (hs : Seed x y) (hw : w^2+1=2*X) (hz : 2*(z^2+1)=Y)
    (p t : ℤ) (hp : 0<p) (ht : 0<t) (hu : p^2-8*t^2=1) (hst : State p t)
    (n : ℕ) (hn : 0<n) (hr : run (2*p^2-1) (4*p*t) x y n = (X,Y)) : False := by
  let a := 2*p^2-1
  let b := 4*p*t
  have hnorm : a^2-2*b^2=1 := by
    unfold a b
    linear_combination 4*p^2*hu
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=2*k by omega,twice _ _ _ _ _ hnorm] at hr
    have hap : 0<a := by unfold a; nlinarith
    apply higher x y X Y w z hs hw hz a (2*p*t) hap (by positivity) (by
      unfold a
      linear_combination 4*p^2*hu) (step_state hst) k (by omega)
    change run (2*a^2-1) (2*a*b) x y k = (X,Y) at hr
    rw [show 4*a*(2*p*t) = 2*a*b by unfold b; ring]
    exact hr
  · rw [hk] at hr
    obtain ⟨e,he,h1,h2⟩ := odd_step a b x y k hnorm
    change run a b x y (2*k+1) = (X,Y) at hr
    rw [hr] at h1 h2
    dsimp only at h1 h2
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply jacobi_block p t a e w hp ht hu hst rfl he
      left
      rw [hw,show e*32*p*t=2*(e*2*b*2) by unfold b; ring]
      exact (Int.ModEq.refl _).mul h1
    · apply jacobi_block p t a e z hp ht hu hst rfl he
      right
      rw [hz,show e*20*p*t=e*b*5 by unfold b; ring]
      exact h2
termination_by n
decreasing_by omega

theorem four_res (x y : ℤ) (n : ℕ) :
    (run 3 2 x y (4*n)).1 % 8 = x%8 ∧ (run 3 2 x y (4*n)).2 % 8 = y%8 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 4*(n+1)=4*n+1+1+1+1 by omega,run,run,run,run]
    dsimp
    omega

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 2*Y^2-X^2=7)
    (hw : w^2+1=2*X) (hz : 2*(z^2+1)=Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  have hsq (a : ℤ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
    have hh : a ≡ a%8 [ZMOD 8] := by simp [Int.ModEq]
    rw [show a^2%8=(a%8)^2%8 from hh.pow 2]
    have h0 : 0 ≤ a%8 := by omega
    have h1 : a%8 ≤ 7 := by omega
    generalize a%8 = u at h0 h1 ⊢
    interval_cases u <;> decide
  have hw' := hsq w
  have hz' := hsq z
  let k := n/4
  have hh := four_res x y k
  rcases (show n=4*k ∨ n=4*k+1 ∨ n=4*k+1+1 ∨ n=4*k+1+1+1 by unfold k; omega)
    with h|h|h|h
  · rw [h,show 4*k=2*(2*k) by omega, twice 3 2 x y _ (by decide)] at hr
    change run 17 12 x y (2*k) = (X,Y) at hr
    rw [twice 17 12 x y _ (by decide)] at hr
    exact (higher x y X Y w z hs hw hz 17 6 (by decide) (by decide) (by decide)
      (by unfold State; decide) k (by omega) hr).elim
  all_goals
    rw [h] at hr
    simp only [run,Prod.mk.injEq] at hr
    unfold Seed at hs
    exfalso
    omega
#print axioms pell_solution

/-- The balanced equation in the original four signed coordinates. -/
theorem pair_minus_one (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -1) : a*b*c*d=0 := by
  have ha : a= -b-1 := by omega
  have hd : d=2-c := by omega
  subst a d
  let X := (b+1)^2+b^2
  let Y := c^2+(2-c)^2
  have hn : 2*Y^2-X^2=7 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : (2*b+1)^2+1=2*X := by unfold X; ring
  have hz : 2*((c-1)^2+1)=Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (2*b+1)]
  have hy : 0<Y := by nlinarith [sq_nonneg (c-1)]
  rcases pell_solution X Y (2*b+1) (c-1) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-1)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(2-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -1 ∧ a+b ≠ 2 := by
  refine ⟨fun h => hne (pair_minus_one a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_one c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms pair_minus_one
#print axioms exclude_pair

private theorem pair_one (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b=1) : a*b*c*d=0 := by
  have ha : a=1-b := by omega
  have hd : d= -c := by omega
  subst a d
  have h : (1-b)*b * (5*(b^2-b+1)) = 0 := by linear_combination -hf
  have ht : 0 < 5*(b^2-b+1) := by nlinarith [sq_nonneg (2*b-1)]
  rw [(mul_eq_zero.mp h).resolve_right (ne_of_gt ht)]
  ring

/-- By permutation the same dichotomy holds for all six pair sums. -/
theorem pair_range (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≤ -2 ∨ 3 ≤ a+b := by
  have h01 : a+b ≠ 1 := fun h => hne (pair_one a b c d hs hf h)
  have h00 : a+b ≠ 0 := by
    intro h
    have ht := pair_one c d a b (by omega) (by linarith) (by omega)
    apply hne
    linear_combination ht
  have := exclude_pair a b c d hs hf hne
  omega

#print axioms pair_range
end BalancedPell



/-!
The balanced fifth-power equation with pair sums -2 and 3.
The Pell form is 3Y² - 2X² = 43. No bound on the coordinates.
-/
open scoped NumberTheorySymbols
namespace BalancedTwo
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+3*b*z.2, 2*b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=4 ∧ y=5) ∨ (x=10 ∧ y=9)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 3*Y^2-2*X^2=43) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 5 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 18
  · have hb : X ≤ 22 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      have hu : ∀ x y : Fin 23, 3*(y.val:ℤ)^2-2*(x.val:ℤ)^2=43 →
          (x.val=4 ∧ y.val=5) ∨ (x.val=10 ∧ y.val=9) := by decide +kernel
      have hh := hu ⟨X.toNat,by omega⟩ ⟨Y.toNat,by omega⟩
      dsimp only at hh
      rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] at hh
      omega
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 5*X-6*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 6*Y-5*X by omega) (show 0 ≤ 6*Y+5*X by omega)]
  have hv : 0 < 5*Y-4*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 4*X-5*Y by omega) (show 0 ≤ 4*X+5*Y by omega)]
  have hv' : 5*Y-4*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (5*X-6*Y) (5*Y-4*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-6*b^2=1) :
    run a b x y (2*n) = run (2*a^2-1) (2*a*b) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, run,run,ih,run]
    dsimp
    congr 1
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).1 * hn
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).2 * hn


def cf (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := cf a b n
    (a*z.1+6*b*z.2,b*z.1+a*z.2)

theorem shift (a b x y : ℤ) (n k : ℕ) :
    run a b x y (n+k) =
    ((cf a b k).1*(run a b x y n).1 + 3*(cf a b k).2*(run a b x y n).2,
     2*(cf a b k).2*(run a b x y n).1 + (cf a b k).1*(run a b x y n).2) := by
  induction k with
  | zero => simp [cf]
  | succ k ih =>
    rw [← Nat.add_assoc,run,ih,cf]
    dsimp
    congr 1 <;> ring

theorem stretch (a b x y : ℤ) (k n : ℕ) :
    run a b x y (k*n) = run (cf a b k).1 (cf a b k).2 x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,shift,ih,run]

theorem period (x y m : ℤ) (k n : ℕ) (hk : 0 < k)
    (h : (cf 5 2 k).1 ≡ 1 [ZMOD m] ∧ (cf 5 2 k).2 ≡ 0 [ZMOD m]) :
    (run 5 2 x y n).1 ≡ (run 5 2 x y (n%k)).1 [ZMOD m] ∧
    (run 5 2 x y n).2 ≡ (run 5 2 x y (n%k)).2 [ZMOD m] := by
  by_cases hn : n < k
  · rw [Nat.mod_eq_of_lt hn]; exact ⟨.refl _,.refl _⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_comm k j,shift,Nat.add_mod_right]
  obtain ⟨h1,h2⟩ := period x y m k j hk h
  constructor
  · simpa using (h.1.mul h1).add (((Int.ModEq.refl 3).mul h.2).mul h2)
  · simpa using (((Int.ModEq.refl 2).mul h.2).mul h1).add (h.1.mul h2)
termination_by n
decreasing_by omega

def valid (m : ℕ) (r : ℤ × ℤ) : Prop :=
  (∃ z : Fin m, (2*((z.val:ℤ)^2+1)) % m = r.1 % m) ∧
  (∃ z : Fin m, ((z.val:ℤ)^2+9) % m = (2*r.2) % m)

theorem check (x y X Y w z : ℤ) (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hp : (cf 5 2 k).1 ≡ 1 [ZMOD (m:ℤ)] ∧ (cf 5 2 k).2 ≡ 0 [ZMOD (m:ℤ)])
    (hr : run 5 2 x y n = (X,Y)) (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) :
    valid m (run 5 2 x y (n%k)) := by
  have hh := period x y m k n hk hp
  rw [hr] at hh
  have red (u : ℤ) : ∃ v : Fin m, (v.val:ℤ) ≡ u [ZMOD (m:ℤ)] := by
    have hm' : 0 < (m:ℤ) := by omega
    have h0 := Int.emod_nonneg u hm'.ne'
    have h1 := Int.emod_lt_of_pos u hm'
    refine ⟨⟨(u%m).toNat,by omega⟩,?_⟩
    simp [Int.ModEq, Int.toNat_of_nonneg h0]
  obtain ⟨i,hi⟩ := red w
  obtain ⟨j,hj⟩ := red z
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · apply Int.ModEq.trans ((Int.ModEq.refl 2).mul ((hi.pow 2).add (.refl 1)))
    rw [hw]; exact hh.1
  · apply Int.ModEq.trans ((hj.pow 2).add (.refl 9))
    rw [hz]; exact (Int.ModEq.refl 2).mul hh.2

theorem sieve4 (X Y w z : ℤ) (n : ℕ) (hr : run 5 2 4 5 n=(X,Y))
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : 28 ∣ n := by
  have H40 := check 4 5 X Y w z n 40 4 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 4, valid 40 (run 5 2 4 5 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%4,by omega⟩ H40
  dsimp only at R40
  have H13 := check 4 5 X Y w z n 13 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T13 : ∀ i : Fin 7, valid 13 (run 5 2 4 5 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 4 := by
    unfold valid
    decide +kernel
  have R13 := T13 ⟨n%7,by omega⟩ H13
  dsimp only at R13
  have H83 := check 4 5 X Y w z n 83 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T83 : ∀ i : Fin 7, valid 83 (run 5 2 4 5 i.val) → i.val = 0 ∨ i.val = 5 ∨ i.val = 6 := by
    unfold valid
    decide +kernel
  have R83 := T83 ⟨n%7,by omega⟩ H83
  dsimp only at R83
  omega
#print axioms sieve4

theorem sieve10 (X Y w z : ℤ) (n : ℕ) (hr : run 5 2 10 9 n=(X,Y))
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : 84 ∣ n := by
  have H40 := check 10 9 X Y w z n 40 4 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 4, valid 40 (run 5 2 10 9 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%4,by omega⟩ H40
  dsimp only at R40
  have H13 := check 10 9 X Y w z n 13 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T13 : ∀ i : Fin 7, valid 13 (run 5 2 10 9 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 6 := by
    unfold valid
    decide +kernel
  have R13 := T13 ⟨n%7,by omega⟩ H13
  dsimp only at R13
  have H83 := check 10 9 X Y w z n 83 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T83 : ∀ i : Fin 7, valid 83 (run 5 2 10 9 i.val) → i.val = 0 ∨ i.val = 1 := by
    unfold valid
    decide +kernel
  have R83 := T83 ⟨n%7,by omega⟩ H83
  dsimp only at R83
  have H11 := check 10 9 X Y w z n 11 3 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T11 : ∀ i : Fin 3, valid 11 (run 5 2 10 9 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R11 := T11 ⟨n%3,by omega⟩ H11
  dsimp only at R11
  omega
#print axioms sieve10

/- Seed (4,5). Two half powers give simultaneous restrictions modulo 19. -/
def Cycle (p r : ℤ) : Prop :=
  (p%76=49 ∧ r%76=13) ∨ (p%76=13 ∧ r%76=33) ∨ (p%76=33 ∧ r%76=49)

theorem cycle_next (p r : ℤ) (h : Cycle p r) : Cycle (2*p^2-1) (2*r^2-1) := by
  have red (w : ℤ) : (2*w^2-1)%76=(2*(w%76)^2-1)%76 := by
    have hw : w ≡ w%76 [ZMOD 76] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl 2).mul (hw.pow 2)).sub (.refl 1)
  unfold Cycle at *
  rw [red,red r]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide

theorem no19 (p z : ℤ) (hp : 0<p) (hm : p%76=13 ∨ p%76=33)
    (hz : z^2 ≡ -19 [ZMOD p]) : False := by
  have hj : J(-19 | p.toNat) = -1 := by
    rw [jacobiSym.mod_right _ (show Odd p.toNat by rw [Nat.odd_iff]; omega)]
    change J(-19 | p.toNat%76) = -1
    rcases (show p.toNat%76=13 ∨ p.toNat%76=33 by omega) with h|h <;> rw [h] <;> norm_num
  rw [← jacobiSym.mod_left' (show z^2%(p.toNat:ℤ) = -19%(p.toNat:ℤ) by
    rw [Int.toNat_of_nonneg hp.le]; exact hz),jacobiSym.pow_left] at hj
  nlinarith [sq_nonneg (J(z | p.toNat))]

theorem minus_seed (p q Y z : ℤ) (n : ℕ) (hn : Odd n) (hu : p^2-6*q^2=1)
    (hr : (run p q 4 5 (2*n)).2=Y) (hz : z^2+9=2*Y) :
    z^2 ≡ -19 [ZMOD p] := by
  rw [twice _ _ _ _ _ hu] at hr
  have hh (k : ℕ) : (run (2*p^2-1) (2*p*q) 4 5 k).2 ≡ (-1)^k*5 [ZMOD p] := by
    induction k with
    | zero => simp [run,Int.ModEq]
    | succ k ih =>
      rw [run,pow_succ' (-1:ℤ) k]
      dsimp only
      apply Int.ModEq.trans (b := -(run (2*p^2-1) (2*p*q) 4 5 k).2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-4*q*(run (2*p^2-1) (2*p*q) 4 5 k).1-2*p*(run (2*p^2-1) (2*p*q) 4 5 k).2,?_⟩
        ring
      · simpa using ih.neg
  have h := hh n
  rw [hr,hn.neg_one_pow] at h
  rw [show z^2=2*Y-9 by omega,show (-19:ℤ)=2*(-1*5)-9 by decide]
  exact ((Int.ModEq.refl 2).mul h).sub (.refl _)

theorem first (Y z p q r s : ℤ) (k : ℕ) (hk : 0 < k) (hz : z^2+9=2*Y)
    (hp : 0<p) (hr : 0<r) (hu : p^2-6*q^2=1) (hv : r^2-6*s^2=1)
    (hc : Cycle p r) (h1 : (run p q 4 5 (2*(7*k))).2=Y)
    (h2 : (run r s 4 5 (2*k)).2=Y) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 2*(7*k)=2*(2*(7*j)) by omega,twice _ _ _ _ _ hu] at h1
    rw [show 2*k=2*(2*j) by omega,twice _ _ _ _ _ hv] at h2
    exact first Y z (2*p^2-1) (2*p*q) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by nlinarith) (by linear_combination 4*p^2*hu)
      (by linear_combination 4*r^2*hv) (cycle_next p r hc) h1 h2
  · have h := minus_seed p q Y z (7*k) ((show Odd 7 by decide).mul ho) hu h1 hz
    have h' := minus_seed r s Y z k ho hv h2 hz
    unfold Cycle at hc
    by_cases h0 : p%76=49
    · exact no19 r z hr (by omega) h'
    · exact no19 p z hp (by omega) h
termination_by k
decreasing_by omega
#print axioms first

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-251)
    (hj : J(m*251 | L.toNat) = -1)
    (hr : L ≡ p*x^2 [ZMOD a] ∨ L ≡ -(p*x^2) [ZMOD a]) : False := by
  have ha' : (a.toNat:ℤ) = a := by omega
  have hp' : (p.toNat:ℤ) = p := by omega
  have hl' : (L.toNat:ℤ) = L := by omega
  have ha4' : a.toNat%4=1 := by omega
  have hp4' : p.toNat%4=1 := by omega
  have hw : J(p | a.toNat) = 1 := by
    have H := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd p.toNat by rw [Nat.odd_iff]; omega) ha4'
    rw [hp',ha'] at H
    rw [H, ← neg_one hp4']
    apply jacobiSym.mod_left'
    rw [hp']
    exact Int.modEq_iff_dvd.mpr ⟨-2*p, by rw [hpa]; ring⟩
  have hlw := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd L.toNat by rw [Nat.odd_iff]; omega) ha4'
  rw [hl',ha'] at hlw
  have hpos : 0 ≤ J(a | L.toNat) := by
    rw [← hlw]
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = p*x^2 % (a.toNat:ℤ) by rw [ha']; exact h),
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = -(p*x^2) % (a.toNat:ℤ) by rw [ha']; exact h),
        ← neg_one_mul, jacobiSym.mul_left,neg_one ha4',one_mul,
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
  have hh : J(251 | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

def State (p t : ℤ) : Prop :=
  (p%58985=17444 ∧ t%58985=43905) ∨
  (p%58985=38026 ∧ t%58985=35160) ∨
  (p%58985=36771 ∧ t%58985=21315) ∨
  (p%58985=45556 ∧ t%58985=21355) ∨
  (p%58985=41791 ∧ t%58985=17550) ∨
  (p%58985=1631 ∧ t%58985=25120) ∨
  (p%58985=11671 ∧ t%58985=11275) ∨
  (p%58985=31751 ∧ t%58985=48965) ∨
  (p%58985=26731 ∧ t%58985=40140) ∨
  (p%58985=4141 ∧ t%58985=31395) ∨
  (p%58985=25476 ∧ t%58985=7510) ∨
  (p%58985=29241 ∧ t%58985=13825) ∨
  (p%58985=38026 ∧ t%58985=6255) ∨
  (p%58985=36771 ∧ t%58985=50220) ∨
  (p%58985=45556 ∧ t%58985=51435) ∨
  (p%58985=41791 ∧ t%58985=46455) ∨
  (p%58985=1631 ∧ t%58985=55200) ∨
  (p%58985=11671 ∧ t%58985=40180) ∨
  (p%58985=31751 ∧ t%58985=20060) ∨
  (p%58985=26731 ∧ t%58985=10060) ∨
  (p%58985=4141 ∧ t%58985=2490) ∨
  (p%58985=25476 ∧ t%58985=36415) ∨
  (p%58985=29241 ∧ t%58985=43905)

theorem step_state {p t : ℤ} (hs : State p t) : State (2*p^2-1) (2*p*t) := by
  have hp : p ≡ p%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have ht : t ≡ t%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have h : (2*p^2-1)%58985 = (2*(p%58985)^2-1)%58985 :=
    ((Int.ModEq.refl 2).mul (hp.pow 2)).sub (.refl _)
  have h' : (2*p*t)%58985 = (2*(p%58985)*(t%58985))%58985 :=
    ((Int.ModEq.refl 2).mul hp).mul ht
  unfold State at *
  rw [h,h']
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide +kernel

theorem residue_table {p t L : ℤ} (hs : State p t) (hl : 0<L) (ho : L%2=1)
    (he : L=27*t+p ∨ L=27*t-p) : J(235*251 | L.toNat) = -1 := by
  have hp : p ≡ p%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have ht : t ≡ t%58985 [ZMOD 58985] := by simp [Int.ModEq]
  change J(↑(58985:ℕ) | L.toNat) = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide)
     (show Odd L.toNat by rw [Nat.odd_iff]; omega), Int.toNat_of_nonneg hl.le]
  have H : J(27*(t%58985)+p%58985 | 58985) = -1 ∧
      J(27*(t%58985)-p%58985 | 58985) = -1 := by
    rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> norm_num
  rcases he with rfl|rfl
  · rw [jacobiSym.mod_left' (b:=58985) (((Int.ModEq.refl 27).mul ht).add hp)]
    exact H.1
  · rw [jacobiSym.mod_left' (b:=58985) (((Int.ModEq.refl 27).mul ht).sub hp)]
    exact H.2
#print axioms residue_table
theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-6*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*3*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*2*b*x [ZMOD a] := by
  induction n with
  | zero =>
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
  | succ n ih =>
    obtain ⟨e,he,hx,hy⟩ := ih
    let z := run a b x y (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, run, run]
    refine ⟨-e,by omega,?_,?_⟩
    · apply Int.ModEq.trans (b := -z.1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.1-6*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-4*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg

theorem second (X w p t : ℤ) (k : ℕ) (hk : 0<k) (hw : 2*(w^2+1)=X)
    (hp : 0<p) (ht : 0<t) (hu : p^2-24*t^2=1) (hs : State p t)
    (hp4 : p%4=1) (ht2 : t%2=0)
    (hr : (run (2*p^2-1) (4*p*t) 10 9 k).1=X) : False := by
  let a := 2*p^2-1
  let b := 4*p*t
  have ha : a=2*p^2-1 := rfl
  have ha' : a=48*t^2+1 := by linarith
  have hap : 0<a := by nlinarith
  have ha4 : a%4=1 := by omega
  have hn : a^2-6*b^2=1 := by unfold a b; linear_combination 4*p^2*hu
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show k=2*j by omega, twice _ _ _ _ _ hn] at hr
    apply second X w a (2*p*t) j (by omega) hw hap (by positivity) (by
      unfold a
      linear_combination 4*p^2*hu) (step_state hs) ha4 (by rw [mul_assoc]; omega)
    rw [show 4*a*(2*p*t)=2*a*b by unfold b; ring]
    exact hr
  rw [hj] at hr
  obtain ⟨e,he,hx,_⟩ := odd_step a b 10 9 j hn
  change (run a b 10 9 (2*j+1)).1=X at hr
  rw [hr,← hw] at hx
  let L := 27*t-e*p
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hl : L=27*t+p ∨ L=27*t-p := by unfold L; rcases he with rfl|rfl <;> simp
  have hp27 : p < 27*t := by nlinarith
  have hpos : 0<L := by omega
  have ho : L%2=1 := by omega
  apply no_residue a p L 235 w hap hp hpos ha4 hp4 ho ha
  · refine ⟨16*(27*t+e*p),?_⟩
    unfold L
    linear_combination 235*ha + 486*hu + 16*p^2*he2
  · exact residue_table hs hpos ho hl
  have h : L ≡ e*(p*w^2) [ZMOD a] := by
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hx
    have hh : 2*(e*(p*w^2)-L) = a*(54*t-e*p*v) := by
      unfold L
      unfold b at hv
      linear_combination -e*p*hv - 54*t*ha + 108*p^2*t*he2
    apply Int.modEq_iff_dvd.mpr
    refine ⟨p^2*(54*t-e*p*v)-(e*(p*w^2)-L),?_⟩
    linear_combination p^2*hh + (e*(p*w^2)-L)*ha
  rcases he with rfl|rfl
  · left; simpa using h
  · right; simpa using h
termination_by k
decreasing_by omega
#print axioms second

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 3*Y^2-2*X^2=43)
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  exfalso
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,hk⟩ := sieve4 X Y w z n hr hw hz
    have h1 := congrArg Prod.snd hr
    have h2 := congrArg Prod.snd hr
    rw [show n=2*(2*(7*k)) by omega,stretch] at h1
    rw [show n=14*(2*k) by omega,stretch] at h2
    apply first Y z 49 20 43374646022449 17707625088140 k (by omega) hz
      (by decide) (by decide) (by decide) (by decide) (by unfold Cycle; decide)
    · exact h1
    · rw [show cf 5 2 14 = (43374646022449,17707625088140) by decide +kernel] at h2
      exact h2
  · obtain ⟨k,hk⟩ := sieve10 X Y w z n hr hw hz
    let p : ℤ := 326413281862167585765324417031740390672049
    let t : ℤ := 66628832152464491044351152423517323360210
    have h := congrArg Prod.fst hr
    rw [show n=42*(2*k) by omega,stretch,
      show cf 5 2 42 = (p,2*t) by unfold p t; decide +kernel] at h
    change (run p (2*t) 10 9 (2*k)).1=X at h
    rw [twice _ _ _ _ _ (by unfold p t; decide)] at h
    apply second X w p t k (by omega) hw (by unfold p; decide) (by unfold t; decide)
      (by unfold p t; decide) (by unfold State p t; decide) (by unfold p; decide)
      (by unfold t; decide)
    rw [show 4*p*t=2*p*(2*t) by ring]
    exact h

theorem pair_minus_two (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -2) : a*b*c*d=0 := by
  have ha : a= -b-2 := by omega
  have hd : d=3-c := by omega
  subst a d
  let X := (b+2)^2+b^2
  let Y := c^2+(3-c)^2
  have hn : 3*Y^2-2*X^2=43 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : 2*((b+1)^2+1)=X := by unfold X; ring
  have hz : (2*c-3)^2+9=2*Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (b+1)]
  have hy : 0<Y := by nlinarith [sq_nonneg (2*c-3)]
  rcases pell_solution X Y (b+1) (2*c-3) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-2)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(3-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -2 ∧ a+b ≠ 3 := by
  refine ⟨fun h => hne (pair_minus_two a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_two c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms reduce_pell
#print axioms pell_solution
#print axioms pair_minus_two
#print axioms exclude_pair
end BalancedTwo



/-!
The balanced fifth-power equation with pair sums -3 and 4.
The Pell form is 4Y² - 3X² = 157. No bound on the coordinates.
-/
open scoped NumberTheorySymbols
namespace BalancedThree
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+4*b*z.2, 3*b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=9 ∧ y=10) ∨ (x=17 ∧ y=16)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 4*Y^2-3*X^2=157) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 7 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 43
  · have hb : X ≤ 49 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      have hu : ∀ x y : Fin 50, 4*(y.val:ℤ)^2-3*(x.val:ℤ)^2=157 →
          (x.val=9 ∧ y.val=10) ∨ (x.val=17 ∧ y.val=16) := by decide +kernel
      have hh := hu ⟨X.toNat,by omega⟩ ⟨Y.toNat,by omega⟩
      dsimp only at hh
      rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] at hh
      omega
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 7*X-8*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 8*Y-7*X by omega) (show 0 ≤ 8*Y+7*X by omega)]
  have hv : 0 < 7*Y-6*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 6*X-7*Y by omega) (show 0 ≤ 6*X+7*Y by omega)]
  have hv' : 7*Y-6*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (7*X-8*Y) (7*Y-6*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-12*b^2=1) :
    run a b x y (2*n) = run (2*a^2-1) (2*a*b) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, run,run,ih,run]
    dsimp
    congr 1
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).1 * hn
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).2 * hn


def cf (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := cf a b n
    (a*z.1+12*b*z.2,b*z.1+a*z.2)

theorem shift (a b x y : ℤ) (n k : ℕ) :
    run a b x y (n+k) =
    ((cf a b k).1*(run a b x y n).1 + 4*(cf a b k).2*(run a b x y n).2,
     3*(cf a b k).2*(run a b x y n).1 + (cf a b k).1*(run a b x y n).2) := by
  induction k with
  | zero => simp [cf]
  | succ k ih =>
    rw [← Nat.add_assoc,run,ih,cf]
    dsimp
    congr 1 <;> ring

theorem stretch (a b x y : ℤ) (k n : ℕ) :
    run a b x y (k*n) = run (cf a b k).1 (cf a b k).2 x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,shift,ih,run]

theorem period (x y m : ℤ) (k n : ℕ) (hk : 0 < k)
    (h : (cf 7 2 k).1 ≡ 1 [ZMOD m] ∧ (cf 7 2 k).2 ≡ 0 [ZMOD m]) :
    (run 7 2 x y n).1 ≡ (run 7 2 x y (n%k)).1 [ZMOD m] ∧
    (run 7 2 x y n).2 ≡ (run 7 2 x y (n%k)).2 [ZMOD m] := by
  by_cases hn : n < k
  · rw [Nat.mod_eq_of_lt hn]; exact ⟨.refl _,.refl _⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_comm k j,shift,Nat.add_mod_right]
  obtain ⟨h1,h2⟩ := period x y m k j hk h
  constructor
  · simpa using (h.1.mul h1).add (((Int.ModEq.refl 4).mul h.2).mul h2)
  · simpa using (((Int.ModEq.refl 3).mul h.2).mul h1).add (h.1.mul h2)
termination_by n
decreasing_by omega

def valid (m : ℕ) (r : ℤ × ℤ) : Prop :=
  (∃ z : Fin m, ((z.val:ℤ)^2+9) % m = (2*r.1) % m) ∧
  (∃ z : Fin m, (2*((z.val:ℤ)^2+4)) % m = r.2 % m)

theorem check (x y X Y w z : ℤ) (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hp : (cf 7 2 k).1 ≡ 1 [ZMOD (m:ℤ)] ∧ (cf 7 2 k).2 ≡ 0 [ZMOD (m:ℤ)])
    (hr : run 7 2 x y n = (X,Y)) (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) :
    valid m (run 7 2 x y (n%k)) := by
  have hh := period x y m k n hk hp
  rw [hr] at hh
  have red (u : ℤ) : ∃ v : Fin m, (v.val:ℤ) ≡ u [ZMOD (m:ℤ)] := by
    have hm' : 0 < (m:ℤ) := by omega
    have h0 := Int.emod_nonneg u hm'.ne'
    have h1 := Int.emod_lt_of_pos u hm'
    refine ⟨⟨(u%m).toNat,by omega⟩,?_⟩
    simp [Int.ModEq, Int.toNat_of_nonneg h0]
  obtain ⟨i,hi⟩ := red w
  obtain ⟨j,hj⟩ := red z
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · apply Int.ModEq.trans ((hi.pow 2).add (.refl 9))
    rw [hw]; exact (Int.ModEq.refl 2).mul hh.1
  · apply Int.ModEq.trans ((Int.ModEq.refl 2).mul ((hj.pow 2).add (.refl 4)))
    rw [hz]; exact hh.2

theorem sieve9 (X Y w z : ℤ) (n : ℕ) (hr : run 7 2 9 10 n=(X,Y))
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : 240 ∣ n := by
  have H40 := check 9 10 X Y w z n 40 12 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 12, valid 40 (run 7 2 9 10 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%12,by omega⟩ H40
  dsimp only at R40
  have H16 := check 9 10 X Y w z n 16 8 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T16 : ∀ i : Fin 8, valid 16 (run 7 2 9 10 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R16 := T16 ⟨n%8,by omega⟩ H16
  dsimp only at R16
  have H29 := check 9 10 X Y w z n 29 15 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T29 : ∀ i : Fin 15, valid 29 (run 7 2 9 10 i.val) → i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 8 := by
    unfold valid
    decide +kernel
  have R29 := T29 ⟨n%15,by omega⟩ H29
  dsimp only at R29
  have H31 := check 9 10 X Y w z n 31 16 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T31 : ∀ i : Fin 16, valid 31 (run 7 2 9 10 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 15 := by
    unfold valid
    decide +kernel
  have R31 := T31 ⟨n%16,by omega⟩ H31
  dsimp only at R31
  omega
#print axioms sieve9

theorem sieve17 (X Y w z : ℤ) (n : ℕ) (hr : run 7 2 17 16 n=(X,Y))
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : 12 ∣ n := by
  have H40 := check 17 16 X Y w z n 40 12 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 12, valid 40 (run 7 2 17 16 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%12,by omega⟩ H40
  dsimp only at R40
  omega
#print axioms sieve17

def Cycle (p r : ℤ) : Prop :=
  (p%172=97 ∧ r%172=45) ∨ (p%172=69 ∧ r%172=93) ∨ (p%172=61 ∧ r%172=97) ∨ (p%172=45 ∧ r%172=69) ∨ (p%172=93 ∧ r%172=61)

theorem cycle_next (p r : ℤ) (h : Cycle p r) : Cycle (2*p^2-1) (2*r^2-1) := by
  have red (w : ℤ) : (2*w^2-1)%172=(2*(w%172)^2-1)%172 := by
    have hw : w ≡ w%172 [ZMOD 172] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl 2).mul (hw.pow 2)).sub (.refl 1)
  unfold Cycle at *
  rw [red,red r]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide

theorem no43 (p z : ℤ) (hp : 0<p) (hm : p%172=45 ∨ p%172=61 ∨ p%172=69 ∨ p%172=93)
    (hz : z^2 ≡ -43 [ZMOD p]) : False := by
  have hj : J(-43 | p.toNat) = -1 := by
    rw [jacobiSym.mod_right _ (show Odd p.toNat by rw [Nat.odd_iff]; omega)]
    change J(-43 | p.toNat%172) = -1
    rcases (show p.toNat%172=45 ∨ p.toNat%172=61 ∨ p.toNat%172=69 ∨ p.toNat%172=93 by omega) with h|h|h|h <;> rw [h] <;> norm_num
  rw [← jacobiSym.mod_left' (show z^2%(p.toNat:ℤ) = -43%(p.toNat:ℤ) by
    rw [Int.toNat_of_nonneg hp.le]; exact hz),jacobiSym.pow_left] at hj
  nlinarith [sq_nonneg (J(z | p.toNat))]

theorem minus_seed (p q X z : ℤ) (n : ℕ) (hn : Odd n) (hu : p^2-12*q^2=1)
    (hr : (run p q 17 16 (2*n)).1=X) (hz : z^2+9=2*X) :
    z^2 ≡ -43 [ZMOD p] := by
  rw [twice _ _ _ _ _ hu] at hr
  have hh (k : ℕ) : (run (2*p^2-1) (2*p*q) 17 16 k).1 ≡ (-1)^k*17 [ZMOD p] := by
    induction k with
    | zero => simp [run,Int.ModEq]
    | succ k ih =>
      rw [run,pow_succ' (-1:ℤ) k]
      dsimp only
      apply Int.ModEq.trans (b := -(run (2*p^2-1) (2*p*q) 17 16 k).1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-8*q*(run (2*p^2-1) (2*p*q) 17 16 k).2-2*p*(run (2*p^2-1) (2*p*q) 17 16 k).1,?_⟩
        ring
      · simpa using ih.neg
  have h := hh n
  rw [hr,hn.neg_one_pow] at h
  rw [show z^2=2*X-9 by omega,show (-43:ℤ)=2*(-1*17)-9 by decide]
  exact ((Int.ModEq.refl 2).mul h).sub (.refl _)

theorem first (X z p q r s : ℤ) (k : ℕ) (hk : 0 < k) (hz : z^2+9=2*X)
    (hp : 0<p) (hr : 0<r) (hu : p^2-12*q^2=1) (hv : r^2-12*s^2=1)
    (hc : Cycle p r) (h1 : (run p q 17 16 (2*(3*k))).1=X)
    (h2 : (run r s 17 16 (2*k)).1=X) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 2*(3*k)=2*(2*(3*j)) by omega,twice _ _ _ _ _ hu] at h1
    rw [show 2*k=2*(2*j) by omega,twice _ _ _ _ _ hv] at h2
    exact first X z (2*p^2-1) (2*p*q) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by nlinarith) (by linear_combination 4*p^2*hu)
      (by linear_combination 4*r^2*hv) (cycle_next p r hc) h1 h2
  · have h := minus_seed p q X z (3*k) ((show Odd 3 by decide).mul ho) hu h1 hz
    have h' := minus_seed r s X z k ho hv h2 hz
    unfold Cycle at hc
    by_cases h0 : p%172=97
    · exact no43 r z hr (by omega) h'
    · exact no43 p z hp (by omega) h
termination_by k
decreasing_by omega
#print axioms first

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-(-499))
    (hj : J(m*(-499) | L.toNat) = -1)
    (hr : L ≡ p*x^2 [ZMOD a] ∨ L ≡ -(p*x^2) [ZMOD a]) : False := by
  have ha' : (a.toNat:ℤ) = a := by omega
  have hp' : (p.toNat:ℤ) = p := by omega
  have hl' : (L.toNat:ℤ) = L := by omega
  have ha4' : a.toNat%4=1 := by omega
  have hp4' : p.toNat%4=1 := by omega
  have hw : J(p | a.toNat) = 1 := by
    have H := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd p.toNat by rw [Nat.odd_iff]; omega) ha4'
    rw [hp',ha'] at H
    rw [H, ← neg_one hp4']
    apply jacobiSym.mod_left'
    rw [hp']
    exact Int.modEq_iff_dvd.mpr ⟨-2*p, by rw [hpa]; ring⟩
  have hlw := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd L.toNat by rw [Nat.odd_iff]; omega) ha4'
  rw [hl',ha'] at hlw
  have hpos : 0 ≤ J(a | L.toNat) := by
    rw [← hlw]
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = p*x^2 % (a.toNat:ℤ) by rw [ha']; exact h),
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = -(p*x^2) % (a.toNat:ℤ) by rw [ha']; exact h),
        ← neg_one_mul, jacobiSym.mul_left,neg_one ha4',one_mul,
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
  have hh : J((-499) | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

def State (p t r s : ℤ) : Prop :=
  (p%25948=22093 ∧ t%25948=18294 ∧ r%25948=17577 ∧ s%25948=20358) ∨
  (p%25948=11589 ∧ t%25948=6588 ∧ r%25948=2133 ∧ s%25948=19292) ∨
  (p%25948=22093 ∧ t%25948=18632 ∧ r%25948=17577 ∧ s%25948=18564) ∨
  (p%25948=11589 ∧ t%25948=21356 ∧ r%25948=2133 ∧ s%25948=6656) ∨
  (p%25948=22093 ∧ t%25948=5320 ∧ r%25948=17577 ∧ s%25948=7384)

theorem step_state {p t r s : ℤ} (hs : State p t r s) :
    State (2*p^2-1) (2*p*t) (2*r^2-1) (2*r*s) := by
  have red (u : ℤ) : u ≡ u%25948 [ZMOD 25948] := by simp [Int.ModEq]
  have h (u : ℤ) : (2*u^2-1)%25948 = (2*(u%25948)^2-1)%25948 :=
    ((Int.ModEq.refl 2).mul ((red u).pow 2)).sub (.refl _)
  have h' (u v : ℤ) : (2*u*v)%25948 = (2*(u%25948)*(v%25948))%25948 :=
    ((Int.ModEq.refl 2).mul (red u)).mul (red v)
  unfold State at *
  rw [h p,h' p t,h r,h' r s]
  rcases hs with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩ <;>
    rw [h1,h2,h3,h4] <;> decide +kernel

def Bad (p t : ℤ) : Prop :=
  (p%25948=11589 ∧ (t%25948=6588 ∨ t%25948=21356)) ∨
  (p%25948=17577 ∧ (t%25948=20358 ∨ t%25948=18564 ∨ t%25948=7384))

theorem residue_table {p t L : ℤ} (hs : Bad p t) (hl : 0<L) (ho : L%2=1)
    (he : L=p+27*t ∨ L=p-27*t) : J(13*(-499) | L.toNat) = -1 := by
  rw [jacobiSym.mod_right _ (show Odd L.toNat by rw [Nat.odd_iff]; omega)]
  change J(-6487 | L.toNat%25948) = -1
  have hh : L.toNat%25948=22335 ∨
      L.toNat%25948=12819 ∨
      L.toNat%25948=7829 ∨
      L.toNat%25948=15349 ∨
      L.toNat%25948=25793 ∨
      L.toNat%25948=9361 ∨
      L.toNat%25948=17345 ∨
      L.toNat%25948=5833 ∨
      L.toNat%25948=9361 ∨
      L.toNat%25948=25793 := by
    unfold Bad at hs
    rcases hs with ⟨h,h'|h'⟩|⟨h,h'|h'|h'⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hh with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
#print axioms residue_table
theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-12*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*4*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*3*b*x [ZMOD a] := by
  induction n with
  | zero =>
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
  | succ n ih =>
    obtain ⟨e,he,hx,hy⟩ := ih
    let z := run a b x y (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, run, run]
    refine ⟨-e,by omega,?_,?_⟩
    · apply Int.ModEq.trans (b := -z.1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.1-8*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-6*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg


theorem block (p t Y z : ℤ) (k : ℕ) (hk : Odd k) (hz : 2*(z^2+4)=Y)
    (hp : 0<p) (ht : 0<t) (hu : p^2-768*t^2=1) (hs : Bad p t)
    (hr : (run (2*p^2-1) (16*p*t) 9 10 k).2=Y) : False := by
  let a := 2*p^2-1
  let b := 16*p*t
  have ha : a=2*p^2-1 := rfl
  have ha' : a=1536*t^2+1 := by linarith
  have hap : 0<a := by nlinarith
  have ha4 : a%4=1 := by omega
  have hp4 : p%4=1 := by unfold Bad at hs; omega
  have ht2 : t%2=0 := by unfold Bad at hs; omega
  have hn : a^2-12*b^2=1 := by unfold a b; linear_combination 4*p^2*hu
  obtain ⟨j,hj⟩ := hk
  rw [hj] at hr
  obtain ⟨e,he,_,hx⟩ := odd_step a b 9 10 j hn
  change (run a b 9 10 (2*j+1)).2=Y at hr
  rw [hr,← hz] at hx
  let L := p-e*27*t
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hl : L=p+27*t ∨ L=p-27*t := by unfold L; rcases he with rfl|rfl <;> simp
  have hp27 : 27*t < p := by nlinarith
  have hpos : 0<L := by omega
  have ho : L%2=1 := by omega
  apply no_residue a p L 13 (p^2*z) hap hp hpos ha4 hp4 ho ha
  · refine ⟨512*(p+e*27*t),?_⟩
    unfold L
    linear_combination 13*ha - 486*hu + 373248*t^2*he2
  · exact residue_table hs hpos ho hl
  have h : L ≡ -(p*(p^2*z)^2) [ZMOD a] := by
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hx
    have hh : 2*(p*z^2+4*L) = a*(216*e*t-p*v) := by
      unfold L
      unfold b at hv
      linear_combination -p*hv - 216*e*t*ha
    let W := p^2*(216*e*t-p*v)-(p*z^2+4*L)
    have h0 : p*z^2+4*L=a*W := by
      unfold W
      linear_combination p^2*hh + (p*z^2+4*L)*ha
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-p^4*W+(2*p^2+1)*L,?_⟩
    linear_combination -p^4*h0 - (2*p^2+1)*L*ha
  exact Or.inr h

theorem second (Y z p t r s : ℤ) (k : ℕ) (hk : 0<k) (hz : 2*(z^2+4)=Y)
    (hp : 0<p) (ht : 0<t) (hr : 0<r) (hs : 0<s)
    (hu : p^2-768*t^2=1) (hv : r^2-768*s^2=1) (hc : State p t r s)
    (h1 : (run (2*p^2-1) (16*p*t) 9 10 (3*k)).2=Y)
    (h2 : (run (2*r^2-1) (16*r*s) 9 10 k).2=Y) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 3*k=2*(3*j) by omega, twice _ _ _ _ _ (by linear_combination 4*p^2*hu)] at h1
    rw [show k=2*j by omega, twice _ _ _ _ _ (by linear_combination 4*r^2*hv)] at h2
    apply second Y z (2*p^2-1) (2*p*t) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by positivity) (by nlinarith) (by positivity)
      (by linear_combination 4*p^2*hu) (by linear_combination 4*r^2*hv) (step_state hc)
    · rw [show 16*(2*p^2-1)*(2*p*t)=2*(2*p^2-1)*(16*p*t) by ring]
      exact h1
    · rw [show 16*(2*r^2-1)*(2*r*s)=2*(2*r^2-1)*(16*r*s) by ring]
      exact h2
  have hb : Bad p t ∨ Bad r s := by unfold Bad; unfold State at hc; omega
  rcases hb with h|h
  · exact block p t Y z (3*k) ((show Odd 3 by decide).mul ho) hz hp ht hu h h1
  · exact block r s Y z k ho hz hr hs hv h h2
termination_by k
decreasing_by omega
#print axioms second

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 4*Y^2-3*X^2=157)
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  exfalso
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,hk⟩ := sieve9 X Y w z n hr hw hz
    let p : ℤ := 2849533762217005969423814659495539159748916737
    let t : ℤ := 102823692792557215686029743715149239651971974
    let r : ℤ := 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001
    let s : ℤ := 3339648829611558663192769652919832450191130305690652995993130199954297231204777351875713199949178372672522907559587499288870327949474450
    have h1 := congrArg Prod.snd hr
    have h2 := congrArg Prod.snd hr
    rw [show n=40*(2*(3*k)) by omega,stretch,
      show cf 7 2 40 = (p,8*t) by unfold p t; decide +kernel] at h1
    rw [show n=120*(2*k) by omega,stretch,
      show cf 7 2 120 = (r,8*s) by unfold r s; decide +kernel] at h2
    change (run p (8*t) 9 10 (2*(3*k))).2=Y at h1
    change (run r (8*s) 9 10 (2*k)).2=Y at h2
    rw [twice _ _ _ _ _ (by unfold p t; decide)] at h1
    rw [twice _ _ _ _ _ (by unfold r s; decide)] at h2
    apply second Y z p t r s k (by omega) hz (by unfold p; decide) (by unfold t; decide)
      (by unfold r; decide) (by unfold s; decide) (by unfold p t; decide)
      (by unfold r s; decide) (by unfold State p t r s; decide)
    · rw [show 16*p*t=2*p*(8*t) by ring]
      exact h1
    · rw [show 16*r*s=2*r*(8*s) by ring]
      exact h2
  · obtain ⟨k,hk⟩ := sieve17 X Y w z n hr hw hz
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.fst hr
    rw [show n=2*(2*(3*k)) by omega,stretch] at h1
    rw [show n=6*(2*k) by omega,stretch] at h2
    apply first X w 97 28 3650401 1053780 k (by omega) hw
      (by decide) (by decide) (by decide) (by decide) (by unfold Cycle; decide)
    · exact h1
    · rw [show cf 7 2 6 = (3650401,1053780) by decide +kernel] at h2
      exact h2

theorem pair_minus_three (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -3) : a*b*c*d=0 := by
  have ha : a= -b-3 := by omega
  have hd : d=4-c := by omega
  subst a d
  let X := (b+3)^2+b^2
  let Y := c^2+(4-c)^2
  have hn : 4*Y^2-3*X^2=157 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : (2*b+3)^2+9=2*X := by unfold X; ring
  have hz : 2*((c-2)^2+4)=Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (2*b+3)]
  have hy : 0<Y := by nlinarith [sq_nonneg (c-2)]
  rcases pell_solution X Y (2*b+3) (c-2) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-3)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(4-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -3 ∧ a+b ≠ 4 := by
  refine ⟨fun h => hne (pair_minus_three a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_three c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms reduce_pell
#print axioms pell_solution
#print axioms pair_minus_three
#print axioms exclude_pair
end BalancedThree




/-!
The balanced equation with arbitrary positive pair-gap u.
Reduce the auxiliary Pell equation by the unit (2u+1) + 2√(u(u+1)).
No claim is made that this preserves the square conditions.
-/
namespace PellReduction
set_option maxHeartbeats 2000000

def D (u : ℤ) : ℤ := u*(u+1)
def K (u : ℤ) : ℤ := (D u)^2+D u+1

theorem transform (u a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -u) :
    let X := a^2+b^2
    let Y := c^2+d^2
    (u+1)*Y^2-u*X^2=K u ∧
    ((u+1)*Y-u*X)^2-D u*(X-Y)^2=K u ∧
    2*X-u^2=(a-b)^2 ∧ 2*Y-(u+1)^2=(c-d)^2 := by
  have ha : a= -b-u := by omega
  have hd : d=u+1-c := by omega
  subst a d
  dsimp only
  unfold K D
  refine ⟨?_,?_,by ring,by ring⟩ <;>
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide) <;>
    linear_combination 4*hf

theorem norm_pos (u : ℤ) (hu : 1≤u) : 0 < K u := by
  unfold K D
  positivity

theorem descent_step (u A r : ℤ) (hu : 1≤u) (ha : 0≤A) (hr : 0≤r)
    (hn : A^2-D u*r^2=K u) (hb : K u < (u+1)*r^2) :
    let a := |(2*u+1)*A-2*D u*r|
    let b := |(2*u+1)*r-2*A|
    b < r ∧ a^2-D u*b^2=K u := by
  have hk := norm_pos u hu
  dsimp only
  constructor
  · unfold D at hn
    have h1 : u*r < A := by
      by_contra! h
      nlinarith only [hk,hn,sq_nonneg r, mul_nonneg (by omega : 0≤u) (sq_nonneg r),
        mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u*r+A by positivity)]
    have h2 : A < (u+1)*r := by
      by_contra! h
      nlinarith only [hb,hn,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A+(u+1)*r by positivity)]
    rw [abs_lt]
    constructor <;> linarith
  · rw [sq_abs,sq_abs]
    unfold D at hn ⊢
    linear_combination hn

inductive Chain (u : ℤ) : ℤ → ℤ → Prop where
  | base (A r : ℤ) (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
      (hb : (u+1)*r^2 ≤ K u) : Chain u A r
  | step (A r : ℤ) (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
      (hlt : |(2*u+1)*r-2*A| < r)
      (next : Chain u |(2*u+1)*A-2*D u*r| |(2*u+1)*r-2*A|) : Chain u A r

theorem reduce (u A r : ℤ) (hu : 1≤u) (ha : 0≤A) (hr : 0≤r)
    (hn : A^2-D u*r^2=K u) : Chain u A r := by
  by_cases hb : (u+1)*r^2 ≤ K u
  · exact .base _ _ ha hr hn hb
  obtain ⟨hlt,he⟩ := descent_step u A r hu ha hr hn (lt_of_not_ge hb)
  exact .step _ _ ha hr hn hlt (reduce u _ _ hu (abs_nonneg _) (abs_nonneg _) he)
termination_by r.toNat
decreasing_by
  have := abs_nonneg ((2*u+1)*r-2*A)
  omega

theorem original (u a b c d : ℤ) (hu : 1≤u) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -u) :
    Chain u |(u+1)*(c^2+d^2)-u*(a^2+b^2)| |(a^2+b^2)-(c^2+d^2)| := by
  apply reduce u _ _ hu (abs_nonneg _) (abs_nonneg _)
  rw [sq_abs,sq_abs]
  exact (transform u a b c d hs hf hp).2.1

private theorem bound (v c A r N : ℤ) (hv : 0<v) (hc : 0<c) (hn : 0<N)
    (hr : v*r^2 ≤ N) (he : A^2 ≤ v*N) (hb : (v+c)^2 < v*N) :
    (A+c*r)^2 < N^2 := by
  have hi : A^2+v*c*r^2 ≤ (v+c)*N := by
    nlinarith only [he,mul_le_mul_of_nonneg_left hr hc.le]
  apply lt_of_mul_lt_mul_left _ hv.le
  nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤v+c by positivity),
    mul_lt_mul_of_pos_right hb hn, mul_nonneg hc.le (sq_nonneg (A-v*r))]

theorem reduced_size (u A r : ℤ) (hu : 2≤u)
    (hn : A^2-D u*r^2=K u) (hb : (u+1)*r^2 ≤ K u) :
    (A+(D u+1)*r)^2 < K u ^ 2 := by
  have hk := norm_pos u (by omega)
  apply bound (u+1) (D u+1) A r (K u) (by omega) (by unfold D; positivity) hk hb
  · have h : D u * r^2 ≤ u*K u := by
      unfold D
      nlinarith only [mul_le_mul_of_nonneg_left hb (by omega : 0≤u)]
    linarith only [h,hn]
  · let x := u-2
    have hx : 0≤x := by unfold x; omega
    have he : (u+1)*K u-(u+1+(D u+1))^2 =
        x^5+12*x^4+56*x^3+123*x^2+118*x+29 := by unfold K D x; ring
    have : 0 < x^5+12*x^4+56*x^3+123*x^2+118*x+29 := by positivity
    linarith only [he,this]

theorem factor (u A r : ℤ) (hn : A^2-D u*r^2=K u) :
    (A-(D u+1)*r)*(A+(D u+1)*r)=K u*(1-r^2) := by
  unfold K at hn ⊢
  linear_combination hn

private theorem dvd_small (N x : ℤ) (hd : N ∣ x) (hs : x^2 < N^2) : x=0 := by
  by_contra hx
  have h := Int.natAbs_le_of_dvd_ne_zero hd hx
  have hu : |N| ≤ |x| := by
    simpa only [Int.natCast_natAbs] using (show (N.natAbs:ℤ) ≤ (x.natAbs:ℤ) by exact_mod_cast h)
  nlinarith [sq_abs N, sq_abs x, mul_nonneg (sub_nonneg.mpr hu)
    (add_nonneg (abs_nonneg x) (abs_nonneg N))]

theorem prime_base (u A r : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
    (hb : (u+1)*r^2 ≤ K u) : A=D u+1 ∧ r=1 := by
  have hk := norm_pos u (by omega)
  have hs := reduced_size u A r hu hn hb
  have hf := factor u A r hn
  have hd : K u ∣ (A-(D u+1)*r)*(A+(D u+1)*r) := ⟨_,hf⟩
  have ha' : 0<A := by nlinarith [show 0≤D u*r^2 by unfold D; positivity]
  have hc : 0≤(D u+1)*r := by unfold D; positivity
  rcases hp.dvd_or_dvd hd with h|h
  · have hm := dvd_small _ _ h (by nlinarith only [hs,mul_nonneg ha hc])
    rw [hm,zero_mul] at hf
    have h0 := (mul_eq_zero.mp hf.symm).resolve_left hk.ne'
    have h1 : r=1 := by nlinarith
    rw [h1,mul_one] at hm
    exact ⟨sub_eq_zero.mp hm,h1⟩
  · have hm := dvd_small _ _ h hs
    linarith

def down (u : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (|(2*u+1)*z.1-2*D u*z.2|, |(2*u+1)*z.2-2*z.1|)

theorem prime_termination (u A r : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (h : Chain u A r) : ∃ n : ℕ, (down u)^[n] (A,r) = (D u+1,1) := by
  induction h with
  | base a b ha hb hn ht =>
    obtain ⟨h1,h2⟩ := prime_base u a b hu hp ha hb hn ht
    exact ⟨0,by simp [h1,h2]⟩
  | step a b _ _ _ _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Function.iterate_succ_apply]
    exact hn

theorem all_prime_gaps (u a b c d : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (hs : a+b+c+d=1) (hf : a^5+b^5+c^5+d^5=1) (hab : a+b= -u) :
    ∃ n : ℕ, (down u)^[n] (|(u+1)*(c^2+d^2)-u*(a^2+b^2)|,
      |(a^2+b^2)-(c^2+d^2)|) = (D u+1,1) :=
  prime_termination u _ _ hu hp (original u a b c d (by omega) hs hf hab)

#print axioms transform
#print axioms descent_step
#print axioms all_prime_gaps
#print axioms original
#print axioms prime_base
end PellReduction



namespace BalancedProgress

theorem pair_range (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≤ -4 ∨ 5 ≤ a+b := by
  have h1 := BalancedPell.pair_range a b c d hs hf hne
  have h2 := BalancedTwo.exclude_pair a b c d hs hf hne
  have h3 := BalancedThree.exclude_pair a b c d hs hf hne
  omega

theorem height (w x y z : ℤ) (hs : w+x+y+z=1)
    (hf : w^5+x^5+y^5+z^5=1) (hne : w*x*y*z ≠ 0) :
    7300 ≤ max (max |w| |x|) (max |y| |z|) := by
  obtain ⟨a,b,c,d,sort,sz,hl,h5,hq,_,hpq,_⟩ :=
    CubicGap.original_bound w x y z hf hs hne
  obtain ⟨hd,hcd,hbc,hab⟩ := sz
  have hm : -a*b*c*(-d) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
  have hr := pair_range (-a) b c (-d) (by omega) (by linarith only [h5]) hm
  have hp : 9 ≤ 2*(a-b)+1 := by omega
  have hq' : 811 ≤ 2*(a-c)+1 := by nlinarith only [hp,hq]
  have ha : 7300 ≤ a := by
    have h := mul_le_mul hp hq' (by decide) (by omega)
    omega
  by_contra! h
  have ht := sort (fun t => if t < 7300 then 0 else 1)
  simp only [if_pos (show |w| < 7300 by omega),if_pos (show |x| < 7300 by omega),
    if_pos (show |y| < 7300 by omega),if_pos (show |z| < 7300 by omega),
    if_neg (not_lt.mpr ha)] at ht
  split_ifs at ht <;> omega

#print axioms pair_range
#print axioms height
end BalancedProgress

