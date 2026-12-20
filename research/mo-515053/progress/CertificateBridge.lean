import BalancedProgress

namespace CertificateBridge
open PellReduction
set_option maxHeartbeats 2000000

def step (u : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2*u+1)*z.1 + 2*(u+1)*z.2, 2*u*z.1+(2*u+1)*z.2)

def Seed (u x y : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ (u+1)*y^2-u*x^2=K u ∧ (u+1)*y^2 ≤ (2*u+1)^2*K u

theorem covers (u X Y : ℤ) (hu : 1≤u) (hx : 0<X) (hy : 0<Y)
    (hn : (u+1)*Y^2-u*X^2=K u) :
    ∃ x y : ℤ, Seed u x y ∧ ∃ n : ℕ, (step u)^[n] (x,y)=(X,Y) := by
  by_cases h : (u+1)*Y^2 ≤ (2*u+1)^2*K u
  · exact ⟨X,Y,⟨hx,hy,hn,h⟩,0,rfl⟩
  have hk := norm_pos u hu
  let P := (2*u+1)*X-2*(u+1)*Y
  let Q := (2*u+1)*Y-2*u*X
  have hP : 0<P := by
    unfold P
    apply sub_pos.mpr
    by_contra! ho
    have h1 := pow_le_pow_left₀ (by positivity) ho 2
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤u by omega),
      congrArg (fun z : ℤ => (2*u+1)^2*z) hn, lt_of_not_ge h]
  have hQ : 0<Q := by
    unfold Q
    apply sub_pos.mpr
    by_contra! ho
    have h1 := pow_le_pow_left₀ (by positivity) ho 2
    linarith only [h1,congrArg (fun z : ℤ => 4*u*z) hn, sq_nonneg Y,
      mul_pos (show 0<u by omega) hk]
  have hl : Q<Y := by
    have hxy : Y<X := by
      by_contra! ho
      have h1 := pow_le_pow_left₀ hx.le ho 2
      have hu' : u+1≤(2*u+1)^2 := by nlinarith
      have h2 : Y^2≤K u := by linarith only [hn,mul_le_mul_of_nonneg_left h1 (show 0≤u by omega)]
      exact h (mul_le_mul hu' h2 (sq_nonneg _) (sq_nonneg _))
    unfold Q
    nlinarith only [mul_pos (show 0<u by omega) (sub_pos.mpr hxy)]
  have he : (u+1)*Q^2-u*P^2=K u := by unfold P Q; linear_combination hn
  obtain ⟨x,y,hs,n,hn'⟩ := covers u P Q hu hP hQ he
  refine ⟨x,y,hs,n+1,?_⟩
  rw [Function.iterate_succ_apply',hn']
  unfold step P Q
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

/-- The remaining proof obligation checked by the separate finite certificates. -/
def VerifiedGap (u : ℤ) : Prop :=
  ∀ x y : ℤ, Seed u x y → ∀ n : ℕ,
  let X := ((step u)^[n] (x,y)).1
  let Y := ((step u)^[n] (x,y)).2
  ∀ a c : ℤ, X=a^2+(-u-a)^2 → Y=c^2+(u+1-c)^2 →
    X=u^2 ∨ Y=(u+1)^2

theorem from_certificate (u a b c d : ℤ) (hu : 1≤u) (hc : VerifiedGap u)
    (hs : a+b+c+d=1) (he : a^5+b^5+c^5+d^5=1) (hp : a+b= -u) : a*b*c*d=0 := by
  have h := (transform u a b c d hs he hp).1
  have hx : 0<a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  have hy : 0<c^2+d^2 := by nlinarith [sq_nonneg (c-d)]
  obtain ⟨x,y,hs',n,hr⟩ := covers u _ _ hu hx hy h
  have hh := hc x y hs' n
  rw [hr] at hh
  have hb : b= -u-a := by omega
  have hd : d=u+1-c := by omega
  rcases hh a c (by simp [hb]) (by simp [hd]) with ht|ht
  · dsimp only at ht
    have hab : a*b=0 := by nlinarith only [ht, congrArg (fun z : ℤ => z^2) hp]
    rw [hab]; ring
  · dsimp only at ht
    have hcd : c*d=0 := by nlinarith only [ht, congrArg (fun z : ℤ => z^2) (show c+d=u+1 by omega)]
    rw [mul_assoc _ c,hcd,mul_zero]

/-- This bound is conditional on the explicitly stated interval of certificates. -/
theorem conditional_height (hc : ∀ u : ℤ, 4≤u → u≤100 → VerifiedGap u)
    (w x y z : ℤ) (hs : w+x+y+z=1)
    (hf : w^5+x^5+y^5+z^5=1) (hne : w*x*y*z ≠ 0) :
    1698181682 ≤ max (max |w| |x|) (max |y| |z|) := by
  obtain ⟨a,b,c,d,sort,sz,hl,h5,_,_,_,hp4⟩ :=
    CubicGap.original_bound w x y z hf hs hne
  obtain ⟨hd,hcd,hbc,hab⟩ := sz
  have hm : -a*b*c*(-d) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
  have hr := BalancedProgress.pair_range (-a) b c (-d) (by omega) (by linarith only [h5]) hm
  have hgap : 101≤a-b := by
    by_contra! h
    exact hm (from_certificate (a-b) (-a) b c (-d) (by omega) (hc _ (by omega) (by omega))
      (by omega) (by linarith only [h5]) (by omega))
  have hp : 203 ≤ 2*(a-b)+1 := by omega
  have ha : 1698181682 ≤ a := by
    have := pow_le_pow_left₀ (show (0:ℤ)≤203 by decide) hp 4
    norm_num at this
    omega
  by_contra! h
  have ht := sort (fun t => if t < 1698181682 then 0 else 1)
  simp only [if_pos (show |w| < 1698181682 by omega),if_pos (show |x| < 1698181682 by omega),
    if_pos (show |y| < 1698181682 by omega),if_pos (show |z| < 1698181682 by omega),
    if_neg (not_lt.mpr ha)] at ht
  split_ifs at ht <;> omega

#print axioms covers
#print axioms from_certificate
#print axioms conditional_height

/-- A reduced positive seed is in the CRT enumeration interval. -/
theorem crt_seed (u x y : ℤ) (hu : 1 ≤ u) (hs : Seed u x y) :
    let A := (u+1)*y-u*x
    let r := x-y
    D u < A ∧ A^2 ≤ (u+1)*K u ∧ D u ∣ A^2-1 ∧
      A^2-K u=D u*r^2 ∧ x=A+(u+1)*r ∧ y=A+u*r := by
  obtain ⟨hx,hy,hk,hl⟩ := hs
  let A := (u+1)*y-u*x
  let r := x-y
  have h0 := norm_pos u hu
  have hd : 0<D u := by unfold D; positivity
  have hn : A^2=K u+D u*r^2 := by unfold A r D; linear_combination hk
  have ha : 0<A := by
    unfold A
    apply sub_pos.mpr
    by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h 2
    nlinarith only [hh,mul_pos (show 0<u by omega) h0, congrArg (fun z : ℤ => u*z) hk,
      mul_pos (show 0<u+1 by omega) (show 0<y^2 by positivity)]
  have hu' : D u < A := by
    by_contra! h
    have ht := pow_le_pow_left₀ ha.le h 2
    unfold K at hn
    nlinarith only [ht,hn,hd,mul_nonneg hd.le (sq_nonneg r)]
  have he : (2*u+1)*x ≤ 2*(u+1)*y := by
    by_contra! h
    have h1 := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [mul_lt_mul_of_pos_left h1 (show 0<u by omega),
      congrArg (fun z : ℤ => (2*u+1)^2*z) hk,hl]
  have hh : (u+1)*r^2 ≤ K u := by
    have h1 : 0 ≤ A-(u+1)*r := by unfold A r; linarith
    have h2 : 0 ≤ A+(u+1)*r := by unfold A r; linarith
    unfold D at hn
    linarith only [hn,mul_nonneg h1 h2]
  have ht : A^2 ≤ (u+1)*K u := by
    unfold D at hn
    linarith only [hn,mul_le_mul_of_nonneg_left hh (show 0≤u by omega)]
  refine ⟨hu',ht,?_,?_,by ring,by ring⟩
  · refine ⟨D u+1+r^2,?_⟩
    change A^2-1=_
    unfold K at hn
    linear_combination hn
  · exact sub_eq_iff_eq_add.mpr (hn.trans (add_comm _ _))

def FiniteGap (u H : ℤ) : Prop :=
  ∀ x y : ℤ, Seed u x y → ∀ n : ℕ,
  let X := ((step u)^[n] (x,y)).1
  let Y := ((step u)^[n] (x,y)).2
  X ≤ 2*H^2 → Y ≤ 2*H^2 → ∀ l m : ℤ, 2*X-u^2=l^2 → 2*Y-(u+1)^2=m^2 →
    X=u^2 ∨ Y=(u+1)^2

theorem finite_height (L : ℤ) (hl : 4≤L)
    (hc : ∀ u : ℤ, 4≤u → u≤L → FiniteGap u ((2*L+3)^4))
    (w x y z : ℤ) (hs : w+x+y+z=1)
    (hf : w^5+x^5+y^5+z^5=1) (hne : w*x*y*z ≠ 0) :
    (2*L+3)^4 < max (max |w| |x|) (max |y| |z|) := by
  let H := (2*L+3)^4
  obtain ⟨a,b,c,d,sort,sz,hlin,h5,_,_,_,hp4⟩ :=
    CubicGap.original_bound w x y z hf hs hne
  obtain ⟨hd,hcd,hbc,hab⟩ := sz
  have hm : -a*b*c*(-d) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
  have hr := BalancedProgress.pair_range (-a) b c (-d) (by omega) (by linarith only [h5]) hm
  have ha : H < a := by
    by_contra! h
    have hgap : a-b≤L := by
      by_contra! hh
      have ht := pow_le_pow_left₀ (show 0≤2*L+3 by omega)
        (show 2*L+3 ≤ 2*(a-b)+1 by omega) 4
      exact (not_lt.mpr (h.trans ht)) hp4
    have ht := transform (a-b) (-a) b c (-d) (by omega) (by linarith only [h5]) (by omega)
    simp only [even_two.neg_pow] at ht
    have pa : 0<a := by omega
    have pc : 0<c := by omega
    obtain ⟨X,Y,hseed,n,hstep⟩ := covers (a-b) (a^2+b^2) (c^2+d^2) (by omega)
      (by positivity) (by positivity) ht.1
    have hh := hc (a-b) (by omega) hgap X Y hseed n
    rw [hstep] at hh
    have hs2 (q : ℤ) (hq : 0 ≤ q) (hqa : q ≤ a) : q^2 ≤ H^2 :=
      pow_le_pow_left₀ hq (hqa.trans h) 2
    have h1 : a^2+b^2 ≤ 2*H^2 := by
      linarith only [hs2 a (by omega) le_rfl,hs2 b (by omega) (by omega)]
    have h2 : c^2+d^2 ≤ 2*H^2 := by
      linarith only [hs2 c (by omega) (by omega),hs2 d (by omega) (by omega)]
    rcases hh h1 h2 _ _ ht.2.2.1 ht.2.2.2 with h3 | h3
    · change a^2+b^2=(a-b)^2 at h3
      nlinarith only [h3,mul_pos (show 0<a by omega) (show 0<b by omega)]
    · change c^2+d^2=(a-b+1)^2 at h3
      rw [show a-b+1=c-d by omega] at h3
      nlinarith only [h3,mul_pos (show 0<c by omega) (show 0<d by omega)]
  by_contra! h
  change max (max |w| |x|) (max |y| |z|) ≤ H at h
  have ht := sort (fun t => if t ≤ H then 0 else 1)
  simp only [if_pos (show |w| ≤ H by omega),if_pos (show |x| ≤ H by omega),
    if_pos (show |y| ≤ H by omega),if_pos (show |z| ≤ H by omega),
    if_neg (not_le.mpr ha)] at ht
  split_ifs at ht <;> omega

#print axioms crt_seed
#print axioms finite_height
end CertificateBridge

