import Denominator
namespace ThreeCurves
open Denominator
set_option maxHeartbeats 5000000

def Test (u v k : ℤ) : Prop :=
  Many (2*u^3*v) (u*v^2*(u^5+k)) ∧
  Many (2*u*v^3) (u^2*v*(v^5-k)) ∧
  Many (-2*u^3*v^3) (u*v*(v^5-k)*(u^5+k))

theorem lift4 (a b P R Q m i j : ℤ) (ha : a%2=0) (hb : b%2=0)
    (hn : Q^2=P*F a b P (R^2)) (hm : m≠0)
    (hi : P^2-b*R^4=m*i) (hj : Q*R=m*j)
    (ho : i%8=4) (hje : j%2=0) (hz : j≠0) : Many a b := by
  have h1 : i=4*(i/4) := by omega
  have h2 : j=2*(j/2) := by omega
  apply start a b P R Q (4*m) (i/4) (j/2) ha hb hn (by exact mul_ne_zero (by decide) hm)
  · rw [hi]
    linear_combination m*h1
  · linear_combination 2*hj+2*m*h2
  · omega
  · omega

theorem residues (u v x y k : ℤ) (hu : u%2=1) (hv : v%2=0)
    (hx : x%2=1) (hy : y%2=0) (hk : k%8=4) :
    (u*x^4-(u^5+k))%8=4 ∧ (v*y^4-(v^5-k))%8=4 ∧
    (v*(u^5+k)*y^4-u*(v^5-k)*x^4)%8=4 := by
  have hx4 : x^4%8=1 := by
    have hh : x^4%8=(x%8)^4%8 :=
      Int.ModEq.pow 4 (show x ≡ x%8 [ZMOD 8] from (Int.emod_emod x 8).symm)
    have h : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
    rcases h with e|e|e|e <;> rw [hh,e] <;> decide
  have ev (a : ℤ) (h : a%2=0) : a^4%8=0 := by
    have hh : a^4%8=(a%8)^4%8 :=
      Int.ModEq.pow 4 (show a ≡ a%8 [ZMOD 8] from (Int.emod_emod a 8).symm)
    have h' : a%8=0 ∨ a%8=2 ∨ a%8=4 ∨ a%8=6 := by omega
    rcases h' with e|e|e|e <;> rw [hh,e] <;> decide
  have hu5 : u^5%8=u%8 := by
    have hh : u^5%8=(u%8)^5%8 :=
      Int.ModEq.pow 5 (show u ≡ u%8 [ZMOD 8] from (Int.emod_emod u 8).symm)
    have h : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
    rcases h with e|e|e|e <;> rw [hh,e] <;> decide
  have hv5 : v^5%8=0 := by rw [pow_succ,Int.mul_emod,ev v hv]; norm_num
  have hy4 := ev y hy
  have h : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
  rw [Int.sub_emod,Int.mul_emod,Int.add_emod,hx4,hu5,hk]
  rw [Int.sub_emod (v*y^4),Int.mul_emod v (y^4),hy4,Int.sub_emod (v^5),hv5,hk]
  rw [Int.sub_emod (v*(u^5+k)*y^4),Int.mul_emod (v*(u^5+k)),hy4,
    Int.mul_emod (u*(v^5-k)),hx4,Int.mul_emod u (v^5-k),Int.sub_emod (v^5),hv5,hk]
  rcases h with e|e|e|e <;> rw [e] <;> norm_num

theorem simultaneous (u v x y k : ℤ)
    (hu : u%2=1) (hv : v%2=0) (hx : x%2=1) (hy : y%2=0)
    (hv0 : v ≠ 0) (hy0 : y ≠ 0) (hk : k%8=4)
    (he : v*(y^2+v^2)^2-u*(x^2+u^2)^2=k) : Test u v k := by
  have hu0 : u≠0 := by omega
  have hx0 : x≠0 := by omega
  have hL : u^5+k≠0 := by
    have h : u^5%2=1 := by
      have hh : u^5%2=(u%2)^5%2 :=
        Int.ModEq.pow 5 (show u ≡ u%2 [ZMOD 2] from (Int.emod_emod u 2).symm)
      rw [hh,hu]; decide
    omega
  let X := x^2+u^2
  let Y := y^2+v^2
  let Z := v*y^2*Y-u*x^2*X
  have hX : X≠0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg _))
  have hY : Y≠0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy0) (sq_nonneg _))
  have os (a : ℤ) (h : a%2=1) : a^2%4=1 := by
    have hh : a^2%4=(a%4)^2%4 :=
      Int.ModEq.pow 2 (show a ≡ a%4 [ZMOD 4] from (Int.emod_emod a 4).symm)
    have h' : a%4=1 ∨ a%4=3 := by omega
    rcases h' with e|e <;> rw [hh,e] <;> decide
  have hZ : Z≠0 := by
    have hyy : y^2%4=0 := by
      have hh : y^2%4=(y%4)^2%4 :=
        Int.ModEq.pow 2 (show y ≡ y%4 [ZMOD 4] from (Int.emod_emod y 4).symm)
      have h' : y%4=0 ∨ y%4=2 := by omega
      rcases h' with e|e <;> rw [hh,e] <;> decide
    have hz : Z%4=2 := by
      unfold Z X
      rw [Int.sub_emod,Int.mul_emod (v*y^2),Int.mul_emod v (y^2),hyy,
        Int.mul_emod (u*x^2),Int.mul_emod u (x^2),Int.add_emod (x^2) (u^2),os x hx,os u hu]
      have h' : u%4=1 ∨ u%4=3 := by omega
      rcases h' with e|e <;> rw [e] <;> norm_num
    omega
  obtain ⟨h1,h2,h3⟩ := residues u v x y k hu hv hx hy hk
  refine ⟨?_,?_,?_⟩
  · apply lift4 _ _ (u*v*x^2) 1 (u*v^2*x*Y) (u*v^2) (u*x^4-(u^5+k)) (x*Y)
    · simp [Int.mul_emod]
    · simp [sq,Int.mul_emod,hv]
    · unfold F Y
      linear_combination u^2*v^3*x^2*he
    · exact mul_ne_zero hu0 (pow_ne_zero _ hv0)
    · ring
    · ring
    · exact h1
    · simp [Y,sq,Int.add_emod,Int.mul_emod,hy,hv]
    · exact mul_ne_zero hx0 hY
  · apply lift4 _ _ (u*v*y^2) 1 (u^2*v*y*X) (u^2*v) (v*y^4-(v^5-k)) (y*X)
    · simp [Int.mul_emod]
    · simp [Int.mul_emod,hv]
    · unfold F X
      linear_combination -u^3*v^2*y^2*he
    · exact mul_ne_zero (pow_ne_zero _ hu0) hv0
    · ring
    · ring
    · exact h2
    · simp [Int.mul_emod,hy]
    · exact mul_ne_zero hy0 hX
  · apply lift4 _ _ (v*(u^5+k)*y^2) x (v*(u^5+k)*y*Z) (v*(u^5+k))
      (v*(u^5+k)*y^4-u*(v^5-k)*x^4) (x*y*Z)
    · simp [Int.mul_emod]
    · rw [Int.mul_emod (u*v*(v^5-k)),Int.mul_emod (u*v),Int.mul_emod u v,hv]
      norm_num
    · unfold F Z X Y
      linear_combination -(v*(u^5+k)*y)^2*(u*x^4-v*y^4)*he
    · exact mul_ne_zero hv0 hL
    · ring
    · ring
    · exact h3
    · rw [Int.mul_emod (x*y), Int.mul_emod x y,hy]; norm_num
    · exact mul_ne_zero (mul_ne_zero hx0 hy0) hZ

#print axioms simultaneous
end ThreeCurves
