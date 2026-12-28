import AnnalsGibbs.DVIIIIdentity
import AnnalsGibbs.DVIIIRatV

/-! Identify the two auxiliary spaces of the rational K with endomorphisms.
The second index is reversed. Its coefficient is the alternating reciprocal
of the positive diagonal weight from DVIIIRatWeights. The two endpoint
checks follow the proof for hyperbolic weights in NormScalarDual. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Complex Matrix Finset
open Step61.Site.Fusion.Spin (Before EndSpace depth opposite)
open Step61.Site.Fusion.Spin.MetricForm (liftA liftB liftA_apply liftB_apply)
open Step61.Site.Fusion.Spin.Pass (Bits)
set_option maxHeartbeats 950000

variable {m k l n : ℕ}

def linearWt (m k : ℕ) : ℂ := (-1:ℂ)^k / (den m k : ℂ)

theorem linearWt_ne (hk : k ≤ m) : linearWt m k ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (ofReal_ne_zero.mpr ((balance m).positive k hk).ne')

theorem linearWt_succ (hk : k < m) :
    p I (m-k) * linearWt m (k+1) = -linearWt m k * p I (k+1) := by
  have h := (balance m).ratio k hk
  rw [one_mul] at h
  have hn (j : ℕ) (hj : j ≤ m) : (den m j : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr ((balance m).positive j hj).ne'
  rw [linearWt,linearWt,pow_succ,← mul_div_assoc,← neg_div,div_mul_eq_mul_div,
    div_eq_div_iff (hn _ hk) (hn _ hk.le)]
  linear_combination (-1:ℂ)^k * h

def linearPack (m : ℕ) : EndSpace m →ₗ[ℂ] Before m where
  toFun A q := A q.1 q.2.rev * linearWt m q.2.rev.val
  map_add' f g := by funext q; simp [add_mul]
  map_smul' b f := by funext q; simp [mul_assoc]

theorem linearPack_bijective (m : ℕ) : Function.Bijective (linearPack m) := by
  constructor
  · intro A B he
    ext i j
    have ht := congrFun he (i,j.rev)
    simp only [linearPack,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev] at ht
    exact mul_right_cancel₀ (linearWt_ne (show j.val ≤ m by omega)) ht
  intro f
  refine ⟨Matrix.of fun i j => f (i,j.rev)/linearWt m j.val,?_⟩
  funext q
  obtain ⟨i,j⟩ := q
  simp only [linearPack,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Fin.rev_rev,
    div_mul_cancel₀ _ (linearWt_ne (show j.rev.val ≤ m by omega))]

theorem linearWt_up (hk : k ≤ m) (hl : l ≤ m) :
    linearWt m (m-l) * (if k-1=l then p I k else 0) =
      -linearWt m (m-k) * (if m-l-1=m-k then p I (m-l) else 0) := by
  by_cases h : k=l+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show m-l=m-k+1 by omega]
    have hh := linearWt_succ (show m-k < m by omega)
    rw [show m-(m-k)=k by omega] at hh
    linear_combination hh
  by_cases h₁ : k=0
  · by_cases h₂ : m=l
    · simp [h₁,h₂,p_zero]
    rw [ite_eq_right (by omega : m-l-1≠m-k),h₁]
    simp [p_zero]
  by_cases h₂ : m=l
  · rw [ite_eq_right (by omega : k-1≠l),h₂]
    simp [p_zero]
  rw [ite_eq_right (by omega : k-1≠l),ite_eq_right (by omega : m-l-1≠m-k)]
  ring

theorem linearWt_down (hk : k ≤ m) (hl : l ≤ m) :
    linearWt m (m-l) * (if min (k+1) m=l then p I (m-k) else 0) =
      -linearWt m (m-k) * (if min (m-l+1) m=m-k then p I (m-(m-l)) else 0) := by
  by_cases h : l=k+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show m-(m-l)=l by omega,
      show m-k=m-l+1 by omega]
    have hh := linearWt_succ (show m-l < m by omega)
    rw [show m-(m-l)=l by omega] at hh
    linear_combination hh
  have h₁ : (if min (k+1) m=l then p I (m-k) else 0) = 0 := by
    split
    · rw [show m-k=0 by omega,p_zero]
    rfl
  have h₂ : (if min (m-l+1) m=m-k then p I (m-(m-l)) else 0) = 0 := by
    split
    · rw [show m-(m-l)=0 by omega,p_zero]
    rfl
  rw [h₁,h₂,mul_zero,mul_zero]

theorem linearL_dual (v : ℂ) (i j : Fin (m+1)) (a b : Bool) :
    linearWt m j.rev.val * L m I v (i,a) (j,b) =
      -linearWt m i.rev.val * L m I (-v-m*I) (j.rev,a) (i.rev,b) := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  have he (r : ℕ) (hr : r ≤ m) : S I (-v-m*I) (m-r) = -S I v r := by
    rw [S,S,Nat.cast_sub hr]
    ring
  have h₁ : S I (-v-m*I) k = -S I v (m-k) := by
    simpa [show m-(m-k)=k by omega] using he (m-k) (by omega)
  have h₂ := he k (by omega)
  cases a <;> cases b <;> simp [L,depth,opposite,Fin.ext_iff]
  · by_cases h : k=l
    · subst l
      simp [h₁,show m-(m-k)=k by omega]
    simp [h,show m-l≠m-k by omega]
  · simpa using linearWt_up (k:=k) (l:=l) (m:=m) (by omega) (by omega)
  · simpa using linearWt_down (k:=k) (l:=l) (m:=m) (by omega) (by omega)
  by_cases h : k=l
  · subst l
    simp [h₂,show m-(m-k)=k by omega]
  simp [h,show m-l≠m-k by omega]

/-- The order of factors is A then B in the matrix product. The
rightmost factor acts first on a vector of the two auxiliary spaces. -/
def linearPair (m : ℕ) (v : ℂ) (a b : Bool) (f : Before m) : Before m := fun q =>
  ((liftA m (L m I (v+I)) * liftB m (L m I v)) *ᵥ
    (fun z => if z.1 = b then f z.2 else 0)) (a,q)

theorem linearPair_apply (v : ℂ) (a b : Bool) (f : Before m) (i j : Fin (m+1)) :
    linearPair m v a b f (i,j) =
      ∑ c : Bool, ∑ k : Fin (m+1), L m I (v+I) (i,a) (k,c) *
        ∑ l : Fin (m+1), L m I v (j,c) (l,b) * f (k,l) := by
  rw [linearPair,← mulVec_mulVec,liftA_apply]
  simp [liftB_apply,mul_ite,Finset.sum_ite_irrel]

theorem linearPair_eq (v : ℂ) (a b : Bool) (G : EndSpace m) :
    linearPair m v a b (linearPack m G) = linearPack m (localAction I v G a b) := by
  funext q
  obtain ⟨i,j⟩ := q
  rw [linearPair_apply]
  change (∑ c : Bool, ∑ k : Fin (m+1), L m I (v+I) (i,a) (k,c) *
    ∑ l : Fin (m+1), L m I v (j,c) (l,b) * (G k l.rev * linearWt m l.rev.val)) =
      localAction I v G a b i j.rev * linearWt m j.rev.val
  rw [localAction_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc,Finset.sum_mul]
  apply congrArg (L m I (v+I) (i,a) (k,c) * ·)
  refine Fintype.sum_equiv (Fin.revPerm (n:=m+1)) _ _ fun l => ?_
  change _ = G k l.rev * -L m I (-v-m*I) (l.rev,c) (j.rev,b) * linearWt m j.rev.val
  linear_combination G k l.rev * linearL_dual v j l c b

def linearK (m : ℕ) (v : ℂ) (a b : Bool) (f : Before m) : Before m :=
  ((v+(m+1:ℕ)*I)*v)⁻¹ • linearPair m v a b f

theorem linearG_ne (m : ℕ) {x : ℝ} (y : ℝ) (hx : x ≠ 0) :
    (pt m x y + (m+1:ℕ)*I) * pt m x y ≠ 0 :=
  (pt_shifts m y hx).scalar_ne m

theorem linearK_eq (v : ℂ) (a b : Bool) (A : EndSpace m) :
    linearK m v a b (linearPack m A) = linearPack m (K I v a b A) := by
  rw [linearK,linearPair_eq,K,map_smul]
  rfl

theorem linearK_sn (v : ℂ) (u w : Bits n) (a b : Bool) (A : EndSpace m) :
    linearK m v a b (linearPack m (action m I v u w A)) =
      linearPack m (action m I v (PassNorm.sn u a) (PassNorm.sn w b) A) := by
  rw [linearK_eq,action_sn]

/-- Compose the physical entries of the original tensor product, in the
order of action on the auxiliary vector. An empty interval acts by identity. -/
def linearPass (m : ℕ) (v : ℂ) (u w : Bits n) (f : Before m) : Before m :=
  (List.finRange n).foldl (fun g j => linearK m v (u j) (w j) g) f

theorem linearPass_eq (v : ℂ) (u w : Bits n) (A : EndSpace m) :
    linearPass m v u w (linearPack m A) = linearPack m (action m I v u w A) := by
  induction n with
  | zero => simp [linearPass,action,word]
  | succ n ih =>
    obtain ⟨⟨a,u⟩,rfl⟩ := (Fin.snocEquiv fun _ : Fin (n+1) => Bool).surjective u
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.snocEquiv fun _ : Fin (n+1) => Bool).surjective w
    change linearPass m v (PassNorm.sn u a) (PassNorm.sn w b) (linearPack m A) =
      linearPack m (action m I v (PassNorm.sn u a) (PassNorm.sn w b) A)
    rw [← linearK_sn,← ih u w]
    simp only [linearPass,List.finRange_succ_last,List.foldl_append,List.foldl_map,
      List.foldl_cons,List.foldl_nil,PassNorm.sn,Fin.snoc_last,Fin.snoc_castSucc]

#print axioms linearWt_ne
#print axioms linearWt_succ
#print axioms linearPack_bijective
#print axioms linearWt_up
#print axioms linearWt_down
#print axioms linearL_dual
#print axioms linearPair_apply
#print axioms linearPair_eq
#print axioms linearG_ne
#print axioms linearK_eq
#print axioms linearK_sn
#print axioms linearPass_eq
end XXZ.AnnalsGibbs.Product.Rational
end
