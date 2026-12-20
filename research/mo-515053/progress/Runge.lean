import CertificateBridge

/-! Integer polynomial certificates for two families of Pell iterates.
Coefficients are stored from low to high. No native_decide is used. -/
namespace Runge
open CertificateBridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
abbrev P := List ℤ

def ev (t : ℤ) : P → ℤ
  | [] => 0
  | a::p => a + t * ev t p

def plus : P → P → P
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def scale (n : ℤ) (p : P) := p.map (n * ·)

def times : P → P → P
  | [],_ => []
  | a::p,q => plus (scale a q) (0 :: times p q)

def sub (p q : P) := plus p (scale (-1) q)

@[simp] theorem ev_plus (t : ℤ) (p q : P) : ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih => cases q <;> simp [plus,ev,ih]; ring

@[simp] theorem ev_scale (t n : ℤ) (p : P) : ev t (scale n p) = n * ev t p := by
  induction p with
  | nil => simp [ev,scale]
  | cons a p ih =>
    change n*a + t * ev t (scale n p) = n * (a + t * ev t p)
    rw [ih]
    ring

@[simp] theorem ev_times (t : ℤ) (p q : P) : ev t (times p q) = ev t p * ev t q := by
  induction p with
  | nil => simp [ev,times]
  | cons a p ih => simp [times,ev,ih]; ring

@[simp] theorem ev_sub (t : ℤ) (p q : P) : ev t (sub p q) = ev t p - ev t q := by
  simp [sub,sub_eq_add_neg]

def pos : P → Bool
  | [] => false
  | a::p => decide (0 < a) && p.all (fun b => decide (0 ≤ b))

theorem ev_nonneg (t : ℤ) (ht : 0 ≤ t) (p : P)
    (h : p.all (fun b => decide (0 ≤ b)) = true) : 0 ≤ ev t p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp at h
    exact add_nonneg h.1 (mul_nonneg ht (ih (by simpa using h.2)))

theorem ev_pos (t : ℤ) (ht : 0 ≤ t) (p : P) (h : pos p = true) : 0 < ev t p := by
  cases p with
  | nil => simp [pos] at h
  | cons a p =>
    simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg h.1 (mul_nonneg ht (ev_nonneg _ ht _ h.2))

def base (i : Bool) (u : ℤ) : ℤ × ℤ :=
  if i then ((u+1)^2+1,(u+1)^2) else (u^2,u^2+1)

def orb (i : Bool) (n : ℕ) (u : ℤ) := (step u)^[n] (base i u)

def prod (i : Bool) (n : ℕ) (u : ℤ) : ℤ :=
  let z := orb i n u
  (2*z.1-u^2)*(2*z.2-(u+1)^2)

def polys (i : Bool) (u : P) : ℕ → P × P
  | 0 => if i then
           let q := times (plus u [1]) (plus u [1])
           (plus q [1],q)
         else
           let q := times u u
           (q,plus q [1])
  | n+1 =>
    let (x,y) := polys i u n
    let r := times (scale 2 u) (plus x y)
    (plus (plus x (scale 2 y)) r,plus y r)

theorem ev_polys (t : ℤ) (i : Bool) (u : P) (n : ℕ) :
    (ev t (polys i u n).1, ev t (polys i u n).2) = orb i n (ev t u) := by
  unfold orb
  induction n with
  | zero => cases i <;> simp [polys,base,ev,pow_two]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp [polys,step]
    constructor <;> ring

def poly (i : Bool) (n : ℕ) (u : P) : P :=
  let (x,y) := polys i u n
  times (sub (scale 2 x) (times u u))
    (sub (scale 2 y) (times (plus u [1]) (plus u [1])))

theorem ev_poly (i : Bool) (n : ℕ) (t : ℤ) (u : P) :
    ev t (poly i n u) = prod i n (ev t u) := by
  unfold prod
  rw [← ev_polys]
  simp [poly,ev,pow_two]

theorem between (l z : ℤ) (hl : 0 ≤ l) (ha : l^2 < z^2) (hb : z^2 < (l+1)^2) :
    False := by
  have h : l < |z| := by
    by_contra! hh
    have := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at this
    omega
  have := pow_le_pow_left₀ (show 0 ≤ l+1 by omega) (show l+1 ≤ |z| by omega) 2
  rw [sq_abs] at this
  omega

def check (i : Bool) (n : ℕ) (T m : ℤ) (l : P) : Bool :=
  let f := scale (m*m) (poly i n [T,1])
  let d := sub f (times l l)
  pos l && pos d && pos (sub (plus (scale 2 l) [1]) d)

theorem ray (i : Bool) (n : ℕ) (T m : ℤ) (l : P) (h : check i n T m l = true)
    (u : ℤ) (hu : T ≤ u) (z : ℤ) : prod i n u ≠ z^2 := by
  intro he
  simp only [check, Bool.and_eq_true] at h
  have ht : 0 ≤ u-T := by omega
  have a := ev_pos _ ht _ h.1.1
  have b := ev_pos _ ht _ h.1.2
  have c := ev_pos _ ht _ h.2
  simp only [ev_sub,ev_scale,ev_plus,ev_times,ev_poly,ev,mul_zero,add_zero,mul_one,
    show T+(u-T)=u by omega,he] at b c
  exact between (ev (u-T) l) (m*z) a.le (by linarith only [b]) (by linarith only [c])

def small (i : Bool) (n : ℕ) : ℤ → List ℤ → Bool
  | _,[] => true
  | u,k::ks =>
    let f := prod i n u
    decide (0 ≤ k ∧ k^2 < f ∧ f < (k+1)^2) && small i n (u+1) ks

theorem interval (i : Bool) (n : ℕ) (a : ℤ) (ks : List ℤ) (h : small i n a ks = true)
    (u : ℤ) (ha : a ≤ u) (hb : u < a + ks.length) (z : ℤ) : prod i n u ≠ z^2 := by
  induction ks generalizing a with
  | nil => simp at hb; omega
  | cons k ks ih =>
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.length_cons] at hb
    by_cases he : a = u
    · subst a
      intro hh
      rw [hh] at h
      exact between k z h.1.1 h.1.2.1 h.1.2.2
    · exact ih (a+1) h.2 (by omega) (by omega)

theorem cert (i : Bool) (n : ℕ) (m : ℤ) (l ks : P)
    (h : (check i n (4+(ks.length:ℤ)) m l && small i n 4 ks) = true)
    (u : ℤ) (hu : 4 ≤ u) (z : ℤ) : prod i n u ≠ z^2 := by
  simp only [Bool.and_eq_true] at h
  by_cases ht : 4+(ks.length:ℤ) ≤ u
  · exact ray i n _ m l h.1 u ht z
  · exact interval i n 4 ks h.2 u hu (by omega) z

#print axioms cert
end Runge
