import QuinticGlobal

/-! Algebraic parts of the polynomial gap argument. The asymptotic theorem
and the winding argument are not asserted by this file. -/
namespace GapSeries
set_option maxHeartbeats 3500000
def I (t p q g : ℤ) :=
  (1280*p^2-12348*t^2)*g^2+55600*p*g*q*t^2-71500*q^2*t^4+
    9975*t^6-73500*p^2*t^4

def J (t p q g : ℤ) :=
  (-16384*p^4+664228*p^2*t^2-733329*t^4)*g^2+
    (3361760*t^2-2903696*p^2)*p*g*q*t^2+(3655220*p^2-4273841*t^2)*q^2*t^4+
    111969*t^8-4884165*p^2*t^6+3680820*p^4*t^4

theorem odd_sq (z : ℤ) (h : z%2=1) : (z:ZMod 8)^2=1 := by
  have e : z^2%8=(z%8)^2%8 :=
    Int.ModEq.pow 2 (show z ≡ z%8 [ZMOD 8] from (Int.emod_emod z 8).symm)
  have h' : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  have he : z^2 ≡ 1 [ZMOD 8] := by
    change z^2%8=1%8
    rcases h' with r|r|r|r <;> rw [e,r] <;> decide
  have hd := Int.modEq_iff_dvd.mp he
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (1-z^2) 8).mpr hd
  push_cast at hz
  exact (sub_eq_zero.mp hz).symm

theorem residues (t p q g : ℤ) (ht : t%2=1) (hp : p%2=1) (hq : q%2=1) (hg : g%2=1) :
    (I t p q g : ZMod 8)=3 ∧ (J t p q g : ZMod 8)=6 := by
  have h4 (z : ℤ) (h : z%2=1) : (z:ZMod 8)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,odd_sq z h,one_pow]
  have h6 : (t:ZMod 8)^6=1 := by
    rw [show (6:ℕ)=4+2 by decide,pow_add,h4 t ht,odd_sq t ht,one_mul]
  have h8 : (t:ZMod 8)^8=1 := by
    rw [show (8:ℕ)=4*2 by decide,pow_mul,h4 t ht,one_pow]
  unfold I J
  push_cast
  rw [h8,h6,h4 t ht,h4 p hp,odd_sq t ht,odd_sq p hp,odd_sq q hq,odd_sq g hg]
  rw [show (55600:ZMod 8)=0 by decide,show (3361760:ZMod 8)=0 by decide,
      show (2903696:ZMod 8)=0 by decide]
  simp only [zero_mul,sub_zero]
  decide

theorem separated (t p q g : ℤ) (ht : t%2=1) (hp : p%2=1) (hq : q%2=1) (hg : g%2=1) :
    1 ≤ |J t p q g| ∧ 1 ≤ |I t p q g*J t p q g-300300*t^14| := by
  obtain ⟨a,b⟩ := residues t p q g ht hp hq hg
  have h : (t:ZMod 8)^14=1 := by
    rw [show (14:ℕ)=2*7 by decide,pow_mul,odd_sq t ht,one_pow]
  have hn : J t p q g ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at b
    exact absurd b (by decide)
  have hm : I t p q g*J t p q g-300300*t^14 ≠ 0 := by
    intro e
    have hh := congrArg (fun k : ℤ => (k:ZMod 8)) e
    push_cast at hh
    rw [a,b,h] at hh
    exact absurd hh (by decide)
  exact ⟨Int.add_one_le_of_lt (abs_pos.mpr hn),Int.add_one_le_of_lt (abs_pos.mpr hm)⟩

def G (p f : ℚ) := 4*p*f*(1+f^2)-1-6*f^2-f^4
def B (p f : ℚ) := 4*p^3*f-6*p^2*f^2-6*p^2+12*p*f-2-2*f^2

def E (x y z c : ℚ) :=
  64*z-80-80*y+x*(-48*z^2+44*z-1+(44*z+10)*y-y^2)+
  x^2*(12*z^3-6*z^2+(-6*z^2+4*z-2)*y-2*y^2)+x^3*(-z^4-2*z^2*y+c*y^2)

theorem rescale (p q f c : ℚ) (hp : p ≠ 0) (hq : q ≠ 0) :
    p^2*q^4*E (1/p^2) (p^2/q^2) (p*(4*p-f)) c =
    q^4*G p f + q^2*B p f - p^4 - 2*p^2 + c := by
  unfold E G B
  field_simp
  ring

theorem leading (w : ℚ) (h : w^4 ≠ 1) :
    G ((w^4+1)/(w^4-1)) ((w+1)/(w-1))=0 := by
  have hw : w-1≠0 := by
    intro e
    rw [sub_eq_zero.mp e] at h
    norm_num at h
  have hh := sub_ne_zero.mpr h
  unfold G
  field_simp
  ring

theorem polynomial_pair (p U V W c : ℝ) (h : U*W=V^2)
    (he : 4*p*V*(W+U)-W^2-6*U*W-U^2+4*p^3*V-6*p^2*U-6*p^2*W+
      12*p*V-2*W-2*U-p^4-2*p^2+c = 0) :
    let u := (p-1)/2
    let v := (p+1)/2
    let X := (U+2*V+W+4*u^2)/8
    let Y := (U-2*V+W+4*v^2)/8
    v*Y^2-u*X^2 = (v^5-u^5)/5+c/64+1/320 ∧
      (2*X-u^2)*(2*Y-v^2)=((U-W)/4)^2 := by
  dsimp only
  constructor
  · linear_combination -he/64 - h/16
  · linear_combination h/4


theorem normalize (t p q n s : ℤ) (ht : 0 < t) (hq : 0 < q)
    (he : 5*AllGaps.L t p q n = 4*t^5+1024*s) :
    let P := (p:ℚ)/t
    let Q := (q:ℚ)/t
    let f := (n:ℚ)/q
    let c := -(1+256*(s:ℚ)/t^5)/5
    Q^4*G P f+Q^2*B P f-P^4-2*P^2+c=0 := by
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  unfold AllGaps.L at he
  dsimp only at he
  have hh := congrArg (fun k : ℤ => (k:ℚ)) he
  push_cast at hh
  dsimp only
  unfold G B
  field_simp
  linear_combination hh/4

theorem avoid_axis (p X Y K w : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hK : 1/128 < K)
    (hn : ((p+1)/2)*Y^2-((p-1)/2)*X^2=K)
    (hs : (2*X-((p-1)/2)^2)*(2*Y-((p+1)/2)^2)=w^2)
    (hy : Y=0) : X < 0 := by
  rw [hy] at hn hs
  by_contra! hx
  have hq : ((p-1)/2)^2 ≤ 1/4 := by nlinarith
  have hl : X ≤ 1/8 := by
    by_contra! hg
    have ha : 0 < 2*X-((p-1)/2)^2 := by linarith
    have hb : 2*0-((p+1)/2)^2 < 0 := by nlinarith
    linarith only [hs, mul_neg_of_pos_of_neg ha hb,sq_nonneg w]
  have h2 := pow_le_pow_left₀ hx hl 2
  linarith only [hn,hK,h2,mul_nonneg h0 (sq_nonneg X)]

theorem norm_lower (p r : ℝ) (hr : r ≤ 1/1000) :
    1/128 < (((p+1)/2)^5-((p-1)/2)^5-4*r)/5 := by
  linarith only [sq_nonneg p, sq_nonneg (p^2), hr]

#print axioms normalize
#print axioms avoid_axis
#print axioms norm_lower


def ii (x y z : ℚ) := (1280-12348*x)*z^2+55600*z-71500+(9975*x-73500)*y

def jj (x y z : ℚ) :=
  (-16384+664228*x-733329*x^2)*z^2+(3361760*x-2903696)*z+
    3655220-4273841*x+(111969*x^2-4884165*x+3680820)*y

theorem scales (t p q n : ℤ) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) :
    let P := (p:ℚ)/t
    let Q := (q:ℚ)/t
    let x := 1/P^2
    let y := P^2/Q^2
    let z := P*(4*P-(n:ℚ)/q)
    (I t p q (4*p*q-t*n) : ℚ) = (t:ℚ)^6*Q^2*ii x y z ∧
    (J t p q (4*p*q-t*n) : ℚ) = (t:ℚ)^8*P^2*Q^2*jj x y z := by
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hp' : 0 < (p:ℚ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  dsimp only
  unfold I J ii jj
  push_cast
  constructor <;> field_simp <;> ring

#print axioms scales

#print axioms separated
#print axioms rescale
#print axioms leading
#print axioms polynomial_pair
end GapSeries
