import AnnalsGibbs.DVIIIRatDecay
import AnnalsGibbs.EndpointLocal

/-! Linear weights. Adapt the site and word maps of Paper117B.Periodic
and the coordinates from ProductPass and NormScalarEntry. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Filter Finset
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (spinLift EndSpace reflected)
open Step61.Site.Fusion.Spin.Pass
open ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {M n d : ℕ} {η v : ℂ}

def site (M : ℕ) (η v : ℂ) (a b : Bool) : Module.End ℂ (EndSpace M) where
  toFun X := localAction η v X a b
  map_add' X Y := by simpa using localAction_linear η v a b 1 1 X Y
  map_smul' c X := by simpa using localAction_linear η v a b c 0 X X

theorem site_one (M : ℕ) (η v : ℂ) (a b : Bool) :
    site M η v a b 1 = (if a=b then scalar M η v else 0) • (1:EndSpace M) := by
  have h : spinLift (1:EndSpace M) = 1 := by
    ext i j
    simp [spinLift,Matrix.one_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  have e := L_inverse M η (-v-M*η)
  rw [show reflected M η (-v-M*η) = v+η by unfold reflected; ring,
      show S η (-v-M*η) M = -v by rw [S,sub_add_cancel],
      show -v-M*η-η = -(v + ((M+1:ℕ):ℂ)*η) by push_cast;ring] at e
  ext i j
  change localAction η v (1:EndSpace M) a b i j = _
  rw [localAction,Matrix.of_apply,h,Matrix.mul_one,Matrix.mul_neg,e]
  simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.ext_iff,
    scalar,S]
  split_ifs <;> simp_all
  ring

def word (M : ℕ) (η v : ℂ) : {n : ℕ} → Bits n → Bits n → Module.End ℂ (EndSpace M) :=
  fun {n} => Nat.rec (motive := fun k => Bits k → Bits k → Module.End ℂ (EndSpace M))
    (fun _ _ => LinearMap.id)
    (fun k W x y => W (Fin.tail x : Bits k) (Fin.tail y) ∘ₗ site M η v (x 0) (y 0)) n

theorem word_cons (M : ℕ) (η v : ℂ) (a b : Bool) (x y : Bits n) :
    word M η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      word M η v x y ∘ₗ site M η v a b := by
  change word M η v (Fin.tail (Fin.cons a x : Bits (n+1)) : Bits n) (Fin.tail (Fin.cons b y : Bits (n+1))) ∘ₗ
    site M η v a b = _
  simp

theorem word_one (M : ℕ) (η v : ℂ) (x y : Bits n) :
    word M η v x y 1 = ((scalar M η v)^n * (1:Matrix (Bits n) (Bits n) ℂ) x y) •
      (1:EndSpace M) := by
  induction n with
  | zero => simp [word,Matrix.one_apply,Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [word_cons,LinearMap.comp_apply,site_one,map_smul,ih,smul_smul]
    simp only [Matrix.one_apply,Fin.cons_inj]
    by_cases hab : a=b <;> by_cases hxy : x=y <;> simp [hab,hxy,pow_succ,mul_comm]

def action (m : ℕ) (η v : ℂ) (x y : Bits n) (A : EndSpace m) :=
  ((scalar m η v)^n)⁻¹ • word m η v x y A

theorem scalar_invariant (hg : scalar M η v ≠ 0) (x y : Bits n) (c : ℂ) :
    action M η v x y (c • 1) = ((1 : Physical n) x y) • (c • (1:EndSpace M)) := by
  rw [action, map_smul, word_one, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

def U (M : ℕ) (η v : ℂ) {n : ℕ} (p : Equiv.Perm (Fin n)) (i j a b : Fin (M+2)) :
    Physical n := Matrix.of fun x y =>
  action (M+1) η v (words p x) (words p y) (Matrix.single i j 1) a b

def entry (m : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    Physical n := Matrix.of fun x y =>
  coords m (action m η v (words p x) (words p y) (unit j)) i

theorem entry_action (m : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (x y : Bits n)
    (G : EndSpace m) :
    (Matrix.of fun i j => entry m η v p i j x y) *ᵥ coords m G =
      coords m (action m η v (words p x) (words p y) G) := by
  let F := coords m ∘ₗ (((scalar m η v)^n)⁻¹ • word m η v (words p x) (words p y))
  have h₁ : F 1 = 0 := by
    have hz := (coords_zero (1:EndSpace m)).mpr ⟨1,(one_smul _ _).symm⟩
    simp only [F, LinearMap.comp_apply, LinearMap.smul_apply, word_one, map_smul,
      hz, smul_zero]
  have he : F (lift (coords m G)) = F G := by rw [lift_coords,map_sub,map_smul,h₁,smul_zero,sub_zero]
  change _ = F G
  rw [← he, lift, map_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

#print axioms site_one
#print axioms word_cons
#print axioms word_one
#print axioms scalar_invariant
#print axioms entry_action
end XXZ.AnnalsGibbs.Product.Rational
end
