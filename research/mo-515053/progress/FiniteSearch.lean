import CertificateBridge

/-! A kernel-checked bounded-height search. No assumptions about the factorization of K. -/
namespace FiniteSearch
open PellReduction CertificateBridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def root (z : ℤ) : ℤ := (z.toNat.sqrt : ℤ)

theorem root_sq (z : ℤ) : root (z^2) = |z| := by
  rw [← sq_abs]
  have h : |z|^2 = ((|z|.toNat^2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow,Int.toNat_of_nonneg (abs_nonneg z)]
  rw [h,root,Int.toNat_natCast,show (|z|.toNat^2).sqrt = |z|.toNat from
    (Nat.eq_sqrt'.mpr ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)⟩).symm,Int.toNat_of_nonneg (abs_nonneg z)]

theorem root_le_of_sq (x z : ℤ) (hx : 0 ≤ x) (h : x^2 ≤ z) : x ≤ root z := by
  have ht : x.toNat^2 ≤ z.toNat := by
    have hs : ((x.toNat^2 : ℕ) : ℤ) ≤ (z.toNat : ℤ) := by
      rw [Nat.cast_pow,Int.toNat_of_nonneg hx]
      omega
    exact_mod_cast hs
  have := Nat.le_sqrt'.mpr ht
  unfold root
  omega

def allBelow : ℕ → (ℤ → Bool) → Bool
  | 0,_ => true
  | k+1,f => f k && allBelow k f

theorem all_ok {n : ℕ} {f : ℤ → Bool} (h : allBelow n f = true) (x : ℤ)
    (hx : 0 ≤ x) (hn : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBelow,Bool.and_eq_true] at h
    by_cases he : x = k
    · rw [he]; exact h.1
    · exact ih h.2 (by omega)

def sq (z : ℤ) := decide ((root z)^2 = z)
theorem sq_true (x l : ℤ) (h : x = l^2) : sq x = true := by
  simp [sq,h,root_sq]

def path (u H : ℤ) : ℕ → (ℤ × ℤ) → Bool
  | 0,z => decide (2*H^2 < z.1 ∨ 2*H^2 < z.2)
  | k+1,z =>
    if 2*H^2 < z.1 ∨ 2*H^2 < z.2 then true else
    (decide (z.1 = u^2 ∨ z.2 = (u+1)^2) ||
      !(sq (2*z.1-u^2) && sq (2*z.2-(u+1)^2))) && path u H k (step u z)

theorem path_ok (u H : ℤ) (hu : 4 ≤ u) (n k : ℕ) (z : ℤ × ℤ)
    (hx : 0 < z.1) (hy : 0 < z.2) (h : path u H k z = true) :
    let w := (step u)^[n] z
    w.1 ≤ 2*H^2 → w.2 ≤ 2*H^2 → ∀ l m : ℤ, 2*w.1-u^2=l^2 → 2*w.2-(u+1)^2=m^2 →
      w.1=u^2 ∨ w.2=(u+1)^2 := by
  have growth (p : ℤ × ℤ) (a : 0 < p.1) (b : 0 < p.2) :
      p.1 ≤ (step u p).1 ∧ p.2 ≤ (step u p).2 := by
    simp only [step]
    constructor <;> nlinarith
  induction n generalizing k z with
  | zero =>
    intro w h1 h2 l m hl hm
    change z.1 ≤ _ at h1
    change z.2 ≤ _ at h2
    have he : ¬(2*H^2 < z.1 ∨ 2*H^2 < z.2) := by omega
    cases k with
    | zero => simp [path,he] at h
    | succ k =>
      have hs : sq (2*z.1-u^2) = true := sq_true _ l hl
      have ht : sq (2*z.2-(u+1)^2) = true := sq_true _ m hm
      simp only [path,if_neg he,hs,ht,Bool.and_true,Bool.not_true,Bool.or_false,
        Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
  | succ n ih =>
    have g := growth z hx hy
    have hx' := hx.trans_le g.1
    have hy' := hy.trans_le g.2
    rw [Function.iterate_succ_apply]
    by_cases he : 2*H^2 < z.1 ∨ 2*H^2 < z.2
    · exact ih 0 _ hx' hy' (by simp only [path,decide_eq_true_eq]; omega)
    cases k with
    | zero => simp [path,he] at h
    | succ k =>
      simp only [path,if_neg he,Bool.and_eq_true] at h
      exact ih k _ hx' hy' h.2

def visit (u H A r : ℤ) : Bool :=
  let x := A+(u+1)*r
  let y := A+u*r
  if 0 < x ∧ 0 < y then path u H 64 (x,y) else true

def candidate (u H A : ℤ) : Bool :=
  let r := root ((A^2-K u)/D u)
  if A^2-K u = D u*r^2 then visit u H A r && visit u H A (-r) else true

def scan (u H : ℤ) : Bool :=
  let top := root ((u+1)*K u)
  allBelow u.toNat fun a =>
    if (a*a-1)%u = 0 then
      allBelow (u+1).toNat fun b =>
        let s := a+u*b
        if (s*s-1)%D u = 0 then
          allBelow ((top / D u).toNat+1) fun k =>
            let A := s + D u*k
            if D u < A ∧ A ≤ top then candidate u H A else true
        else true
    else true

theorem mod_aux (M A a t : ℤ) (hd : M ∣ A^2-1) (h : A=a+M*t) :
    (a*a-1)%M = 0 := by
  apply Int.emod_eq_zero_of_dvd
  obtain ⟨w,hw⟩ := hd
  refine ⟨w-t*(A+a),?_⟩
  rw [h] at hw ⊢
  linear_combination hw

theorem listed (u H A : ℤ) (hu : 4 ≤ u) (h : scan u H = true)
    (ha : D u < A) (hb : A^2 ≤ (u+1)*K u) (hd : D u ∣ A^2-1) :
    candidate u H A = true := by
  let a := A%u
  let q := A/u
  let b := q%(u+1)
  let k := q/(u+1)
  have hu' : 0 < u := by omega
  have hv : 0 < u+1 := by omega
  have hD : 0 < D u := by unfold D; positivity
  have hA : 0 < A := by omega
  have h1 : A=a+u*q := (Int.emod_add_mul_ediv _ _).symm
  have h2 : q=b+(u+1)*k := (Int.emod_add_mul_ediv _ _).symm
  have h3 : A=a+u*b+D u*k := by
    unfold D
    linear_combination h1+u*h2
  have ha0 : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have ha1 : a < u := Int.emod_lt_of_pos _ hu'
  have hb1 : b < u+1 := Int.emod_lt_of_pos _ hv
  have hk0 : 0 ≤ k := Int.ediv_nonneg (Int.ediv_nonneg hA.le hu'.le) hv.le
  have ht := root_le_of_sq A _ hA.le hb
  have hk1 : k ≤ root ((u+1)*K u)/D u := by
    apply (Int.le_ediv_iff_mul_le hD).mpr
    linarith only [h3,ht,ha0,mul_nonneg hu'.le hb0]
  have hm := mod_aux u A a q (dvd_trans (dvd_mul_right u (u+1)) hd) h1
  have hm' := mod_aux _ A _ k hd h3
  unfold scan at h
  dsimp only at h
  have s1 := all_ok h a ha0 (by omega)
  simp only [if_pos hm] at s1
  have s2 := all_ok s1 b hb0 (by omega)
  simp only [if_pos hm'] at s2
  have s3 := all_ok s2 k hk0 (by omega)
  rw [← h3,if_pos ⟨ha,ht⟩] at s3
  exact s3

theorem scan_ok (u H : ℤ) (hu : 4 ≤ u) (h : scan u H = true) : FiniteGap u H := by
  intro x y hs n
  obtain ⟨ha,hb,hd,hr,hx,hy⟩ := crt_seed u x y (by omega) hs
  let A := (u+1)*y-u*x
  let r := x-y
  have hn : A^2-K u=D u*r^2 := hr
  have hl := listed u H A hu h ha hb hd
  have hD : 0 < D u := by unfold D; positivity
  have hv : visit u H A r = true := by
    have e : root ((A^2-K u)/D u) = |r| := by
      rw [hn,Int.mul_ediv_cancel_left _ hD.ne',root_sq]
    simp only [candidate,e,sq_abs,if_pos hn,Bool.and_eq_true] at hl
    rcases le_total 0 r with hp|hp
    · rw [abs_of_nonneg hp] at hl
      exact hl.1
    · rw [abs_of_nonpos hp,neg_neg] at hl
      exact hl.2
  change x = A+(u+1)*r at hx
  change y = A+u*r at hy
  simp only [visit,← hx,← hy,if_pos (And.intro hs.1 hs.2.1)] at hv
  exact path_ok u H hu n 64 (x,y) hs.1 hs.2.1 hv

def grid (L : ℤ) : Bool :=
  allBelow (L-3).toNat fun j => scan (j+4) ((2*L+3)^4)

theorem height (L : ℤ) (hl : 4 ≤ L) (h : grid L = true)
    (w x y z : ℤ) (hs : w+x+y+z=1)
    (hf : w^5+x^5+y^5+z^5=1) (hne : w*x*y*z ≠ 0) :
    (2*L+3)^4 < max (max |w| |x|) (max |y| |z|) := by
  apply finite_height L hl _ w x y z hs hf hne
  intro u hu hu'
  apply scan_ok _ _ hu
  unfold grid at h
  have hh := all_ok h (u-4) (by omega) (by omega)
  rwa [sub_add_cancel] at hh

#print axioms height
end FiniteSearch
