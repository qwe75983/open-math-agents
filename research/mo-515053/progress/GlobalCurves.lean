import ThreeCurves

namespace ThreeCurves
set_option maxHeartbeats 3000000

def Original := ∃ a b c d : ℤ, a*b*c*d ≠ 0 ∧ a^5+b^5+c^5+d^5=1
def Triple := ∃ z w : ℤ, z≠0 ∧ w≠0 ∧ z^5+3*w^5=1

def Core (u v k x y : ℤ) : Prop :=
  u%2=1 ∧ v%2=0 ∧ x%2=1 ∧ y%2=0 ∧ v≠0 ∧ y≠0 ∧
  u^2≠x^2 ∧ v^2≠y^2 ∧ 5*k=4*(v^5-u^5-4) ∧
  v*(y^2+v^2)^2-u*(x^2+u^2)^2=k

theorem two (a b : ℤ) (ha : a≠0) (hb : b≠0) (he : a^5+b^5=1) : False := by
  have hd : a+b ∣ (1:ℤ) := ⟨a^4-a^3*b+a^2*b^2-a*b^3+b^4, by linear_combination -he⟩
  have hm : 1 ≤ a^2+b^2 := by
    have := sq_pos_of_ne_zero ha
    have := sq_pos_of_ne_zero hb
    nlinarith
  have hH : 2 ≤ a^2+b^2 := by
    have h1 := sq_pos_of_ne_zero ha
    have h2 := sq_pos_of_ne_zero hb
    omega
  have h : 5*(a+b)*(a^2+b^2)^2-(a+b)^5=4 := by linear_combination 4*he
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hp|hp
  · rw [hp] at h
    nlinarith
  · rw [hp] at h
    nlinarith [sq_nonneg (a^2+b^2)]

theorem odd5 (a : ℤ) : a^5%2=a%2 := by
  have h : a^5%2=(a%2)^5%2 :=
    Int.ModEq.pow 5 (show a ≡ a%2 [ZMOD 2] from (Int.emod_emod a 2).symm)
  have : a%2=0 ∨ a%2=1 := by omega
  rcases this with e|e <;> rw [h,e] <;> decide

theorem forward (a b c d : ℤ) (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (he : a^5+b^5+c^5+d^5=1) (ho : (a+b)%2=1) (hn : c≠d) :
    ∃ u v k x y, Core u v k x y := by
  let u := a+b
  let v := -(c+d)
  let x := a-b
  let y := c-d
  have hv : v≠0 := by
    intro e
    have h : c= -d := by unfold v at e; omega
    apply two a b ha hb
    rw [h] at he
    linarith
  have h1 : (c+d)%2=0 := by
    have := odd5 a
    have h2 := odd5 b
    have h3 := odd5 c
    have h4 := odd5 d
    omega
  refine ⟨u,v,_,x,y,ho,?_,?_,?_,hv,sub_ne_zero.mpr hn,?_,?_,?_,rfl⟩
  · unfold v; omega
  · unfold x; omega
  · unfold y; omega
  · unfold u x
    intro h
    apply mul_ne_zero ha hb
    linarith
  · unfold v y
    intro h
    apply mul_ne_zero hc hd
    linarith
  · unfold u v x y
    linear_combination -16*he

theorem split (h : Original) : Triple ∨ ∃ u v k x y, Core u v k x y := by
  obtain ⟨a,b,c,d,hn,he⟩ := h
  have ha : a≠0 := by intro e; simp [e] at hn
  have hb : b≠0 := by intro e; simp [e] at hn
  have hc : c≠0 := by intro e; simp [e] at hn
  have hd : d≠0 := by intro e; simp [e] at hn
  have h0 := odd5 a
  have h1 := odd5 b
  have h2 := odd5 c
  have h3 := odd5 d
  by_cases ho : (a+b)%2=1
  · by_cases eq : c=d
    · subst d
      by_cases h : a=c
      · subst a; exact Or.inl ⟨b,c,hb,hc,by linarith⟩
      by_cases h' : b=c
      · subst b; exact Or.inl ⟨a,c,ha,hc,by linarith⟩
      by_cases j : (a+c)%2=1
      · exact Or.inr (forward a c b c ha hc hb hc (by linarith) j h')
      · exact Or.inr (forward b c a c hb hc ha hc (by linarith) (by omega) h)
    · exact Or.inr (forward a b c d ha hb hc hd he ho eq)
  · by_cases eq : a=b
    · subst b
      by_cases h : c=a
      · subst c; exact Or.inl ⟨d,a,hd,ha,by linarith⟩
      by_cases h' : d=a
      · subst d; exact Or.inl ⟨c,a,hc,ha,by linarith⟩
      by_cases j : (c+a)%2=1
      · exact Or.inr (forward c a d a hc ha hd ha (by linarith) j h')
      · exact Or.inr (forward d a c a hd ha hc ha (by linarith) (by omega) h)
    · exact Or.inr (forward c d a b hc hd ha hb (by linarith) (by omega) eq)

theorem recover (u v k x y : ℤ) (h : Core u v k x y) : Original := by
  obtain ⟨hu,hv,hx,hy,_,_,ha,hb,hk,he⟩ := h
  let a := (u+x)/2
  let b := (u-x)/2
  let c := (-v+y)/2
  let d := (-v-y)/2
  have h1 : u=a+b := by unfold a b; omega
  have h2 : v= -(c+d) := by unfold c d; omega
  have h3 : x=a-b := by unfold a b; omega
  have h4 : y=c-d := by unfold c d; omega
  rw [h1,h3] at ha
  rw [h2,h4] at hb
  rw [h1,h2] at hk
  rw [h1,h2,h3,h4] at he
  refine ⟨a,b,c,d,?_,?_⟩
  · have hab : a*b≠0 := by intro h;apply ha;linarith
    have hcd : c*d≠0 := by intro h;apply hb;linarith
    rw [mul_assoc _ c]
    exact mul_ne_zero hab hcd
  · linarith only [hk,he]

theorem global_iff : Original ↔ Triple ∨ ∃ u v k x y, Core u v k x y ∧ Test u v k := by
  constructor
  · intro h
    rcases split h with ht|⟨u,v,k,x,y,hc⟩
    · exact Or.inl ht
    refine Or.inr ⟨u,v,k,x,y,hc,?_⟩
    obtain ⟨hu,hv,hx,hy,hv0,hy0,_,_,hk,he⟩ := hc
    have h1 := odd5 u
    have h2 := odd5 v
    exact simultaneous u v x y k hu hv hx hy hv0 hy0 (by omega) he
  · rintro (⟨z,w,hz,hw,h⟩|⟨u,v,k,x,y,hc,_⟩)
    · exact ⟨z,w,w,w,mul_ne_zero (mul_ne_zero (mul_ne_zero hz hw) hw) hw,by linarith⟩
    · exact recover u v k x y hc

#print axioms forward
#print axioms split
#print axioms recover
#print axioms global_iff
end ThreeCurves
