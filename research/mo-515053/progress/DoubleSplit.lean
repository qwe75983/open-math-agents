import BalancedProgress

/-!
Two simultaneous necessary factorizations at the larger pair gaps
of a balanced solution of the signed fifth-power equation.
-/
namespace DoubleSplit
open PellReduction
set_option maxHeartbeats 1600000

def Split (u H : ℤ) : Prop :=
  ∃ i j : ℤ, K u = i*j ∧ 1 < i ∧ 1 < j ∧ i < H ∧ j < H

theorem quartic (u : ℤ) (hu : 1≤u) :
    u^4 < K u ∧ K u < (u+1)^4 := by
  unfold K D
  constructor
  · have : 0 < 2*u^3+2*u^2+u+1 := by positivity
    linarith only [this]
  · have : 0 < 2*u^3+4*u^2+3*u := by positivity
    linarith only [this]

theorem smaller (x y : ℤ) (h : x ∣ y) (hn : y ≠ 0) : |x| ≤ |y| := by
  have h' := Int.natAbs_le_of_dvd_ne_zero h hn
  simpa only [Int.natCast_natAbs] using (show (x.natAbs:ℤ) ≤ (y.natAbs:ℤ) by exact_mod_cast h')

theorem split (u A r H : ℤ) (hu : 1≤u) (hr : 2≤r)
    (hn : A^2-D u*r^2=K u) (hb : (u+2)^2*(r+1) ≤ H)
    (hk : H ≤ K u) : Split u H := by
  have hq := quartic u hu
  have ha : |A| < (u+1)*r+(u+1)^2 := by
    by_contra! h
    have ht := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at ht
    unfold D at hn
    have hg : 0 ≤ (u+1)*r^2+2*(u+1)^3*r := by positivity
    linarith only [hg, ht, hn, hq.2]
  let x := A-(D u+1)*r
  let y := A+(D u+1)*r
  have hf : x*y=K u*(1-r^2) := factor u A r hn
  have hp := norm_pos u hu
  have hxy : x*y ≠ 0 := by
    rw [hf]
    exact mul_ne_zero hp.ne' (by nlinarith)
  have hl : |x|<H ∧ |y|<H := by
    unfold x y D
    rw [abs_lt] at ha
    rw [abs_lt,abs_lt]
    have hpos : 0 < u*r := by positivity
    have hu2 : 0 < u^2*r := by positivity
    constructor <;> constructor <;> nlinarith
  obtain ⟨i,j,hi,hj,he⟩ := exists_dvd_and_dvd_of_dvd_mul (show K u ∣ x*y from ⟨_,hf⟩)
  have hh : K u = |i| * |j| := by rw [← abs_mul, ← he, abs_of_pos hp]
  have h1 := (smaller i x hi (left_ne_zero_of_mul hxy)).trans_lt hl.1
  have h2 := (smaller j y hj (right_ne_zero_of_mul hxy)).trans_lt hl.2
  refine ⟨|i|,|j|,hh,?_,?_,h1,h2⟩
  · by_contra! h
    nlinarith only [hh,hk,h2,mul_le_mul_of_nonneg_right h (abs_nonneg j)]
  · by_contra! h
    nlinarith only [hh,hk,h1,mul_le_mul_of_nonneg_left h (abs_nonneg i)]
#print axioms split

theorem sizeV (v p r : ℤ) (hv : 45≤v) (hp : 3≤p)
    (hr : r ≤ 2*p^2*(2*v+1)) :
    (v+2)^2*(r+1) ≤ 5*p^2*v^3 := by
  have h : r+1 ≤ p^2*(4*v+3) := by nlinarith
  have he : (v+2)^2*(4*v+3) ≤ 5*v^3 := by
    let t := v-45
    have ht : 0≤t := by unfold t; omega
    have H : 0 ≤ t^3+116*t^2+4337*t+51378 := by positivity
    have hx : 0 ≤ v^3-19*v^2-28*v-12 := by
      have hh : v^3-19*v^2-28*v-12 =
          t^3+116*t^2+4337*t+51378 := by unfold t; ring
      rw [hh]; exact H
    linarith
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (v+2)),
    mul_le_mul_of_nonneg_right he (sq_nonneg p)]

theorem sizeW (w r : ℤ) (hw : 40≤w) (hr : 8*r≤6*w+3) :
    (w+2)^2*(r+1) ≤ w^3 := by
  have h : 8*(r+1) ≤ 6*w+11 := by omega
  have hq : 0 ≤ (2*w-80)*w^2 := by
    exact mul_nonneg (by omega) (sq_nonneg _)
  have hq' : 0≤ 45*w^2-68*w-44 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (w+2)),hq,hq']

theorem sizes (a b c d : ℤ) (hd : 1≤d) (_hc : d≤c) (hb : c≤b) (ha : b<a)
    (hl : a+d+1=b+c) (he : a^5+d^5+1=b^5+c^5)
    (hq : 10*(2*(a-b)+1)^2 < 2*(a-c)+1)
    (hpq : (2*(a-b)+1)*(2*(a-c)+1)<a) :
    Split (a-c) (5*(2*(a-b)+1)^2*(a-c)^3) ∧ Split (a+d) ((a+d)^3) := by
  let p := 2*(a-b)+1
  let v := a-c
  let q := 2*v+1
  let w := a+d
  let n := 2*w+1
  let r := a^2+c^2-(b^2+d^2)
  let t := b^2+c^2-(a^2+d^2)
  have hp : 3≤p := by unfold p; omega
  change 10*p^2<q at hq
  change p*q<a at hpq
  have hv : 5*p^2≤v := by unfold q at hq; omega
  have hv' : 45≤v := by nlinarith only [hp,hv]
  have hw : 45≤w := by unfold v at hv'; unfold w; omega
  have hq0 : 91≤q := by unfold q; omega
  have hn : p+q+5≤n := by unfold p q n v w; omega
  have hf : BalancedGaps.R p q n=0 := by
    rw [show n=2*(b+c)-1 by unfold n w; omega]
    exact BalancedGaps.transform a b c d hl he
  have hlp : p≤q := by unfold p q v; omega
  have hg := (BalancedGaps.basic_bounds p q n (4*p*q-n) (p^2+q^2)
    hp hlp hn rfl rfl hf).1
  have hi : 2*r=p*n-q ∧ 2*t=n-p*q := by
    unfold r t p q n w v
    have hd' : d=b+c-a-1 := by omega
    rw [hd']
    constructor <;> ring
  have ht : 2≤t := by unfold n w at hi; omega
  have hr : 2≤r := by nlinarith only [hi.1,mul_le_mul_of_nonneg_right hp (show 0≤n by omega),hn,hp,hq0]
  constructor
  · have H := (PellReduction.transform v (-a) c b (-d) (by omega)
        (by linarith only [he]) (by unfold v; omega)).2.1
    simp only [even_two.neg_pow] at H
    apply split v _ r _ (by omega) hr H
    · apply sizeV v p r hv' hp
      change r ≤ 2*p^2*q
      nlinarith only [hi.1,mul_pos hg (show 0<p by omega),hq0]
    · have := mul_le_mul_of_nonneg_right hv (show 0≤v^3 by positivity)
      linarith only [this,(quartic v (by omega)).1]
  · have H := (PellReduction.transform w (-a) (-d) b c (by omega)
        (by linarith only [he]) (by unfold w; omega)).2.1
    simp only [even_two.neg_pow] at H
    apply split w ((w+1)*(b^2+c^2)-w*(a^2+d^2)) t _ (by omega) ht
    · unfold t
      rw [← neg_sub (a^2+d^2) (b^2+c^2), even_two.neg_pow]
      exact H
    · apply sizeW w t (by omega)
      unfold n at hi hg
      linarith only [hi.2,hg]
    · have := mul_le_mul_of_nonneg_right (show 1≤w by omega) (show 0≤w^3 by positivity)
      linarith only [this,(quartic w (by omega)).1]
#print axioms sizes

theorem notPrime (u H : ℤ) (hs : Split u H) : ¬ Prime (K u) := by
  obtain ⟨i,j,he,hi,hj,_,_⟩ := hs
  intro hp
  have h1 : i < K u := by nlinarith
  have h2 : j < K u := by nlinarith
  rcases hp.dvd_or_dvd (show K u ∣ i*j by rw [← he]) with h|h
  · have := smaller _ _ h (by omega)
    rw [abs_of_pos (by omega), abs_of_pos (by omega)] at this
    omega
  · have := smaller _ _ h (by omega)
    rw [abs_of_pos (by omega), abs_of_pos (by omega)] at this
    omega

theorem original (x y z t : ℤ) (hs : x+y+z+t=1)
    (he : x^5+y^5+z^5+t^5=1) (hne : x*y*z*t ≠ 0) :
    ∃ a b c d : ℤ, BalancedGaps.Sorted x y z t a b c d ∧ BalancedGaps.Size a b c d ∧
      Split (a-c) (5*(2*(a-b)+1)^2*(a-c)^3) ∧ Split (a+d) ((a+d)^3) ∧
      ¬ Prime (K (a-c)) ∧ ¬ Prime (K (a+d)) := by
  obtain ⟨a,b,c,d,sort,sz,hl,hf,hq,_,hpq,_⟩ := CubicGap.original_bound x y z t he hs hne
  have h := sizes a b c d sz.1 sz.2.1 sz.2.2.1 sz.2.2.2 hl hf hq hpq
  exact ⟨a,b,c,d,sort,sz,h.1,h.2,notPrime _ _ h.1,notPrime _ _ h.2⟩
#print axioms original
end DoubleSplit

