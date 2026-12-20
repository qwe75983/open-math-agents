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
