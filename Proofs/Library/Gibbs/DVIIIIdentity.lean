import AnnalsGibbs.DVIIIWord
import AnnalsGibbs.NormTrace

/-! Operator norm in the rational case. The site and word are those of
DVIIIWord. We adapt the induction in NormStep, NormPass and NormTrace,
using their vector estimates and their trace hypothesis unchanged. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass
open PassNorm (Mat sn sn_sum val stepVec step_id step_energy val_le single_val LinearTrace)
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

theorem word_sn (m : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) :
    word m η v (sn x a) (sn y b) = site m η v a b ∘ₗ word m η v x y := by
  induction n with
  | zero => simp [word,sn]; rfl
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective x
    obtain ⟨⟨j,y⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective y
    change word m η v (sn (Fin.cons i x) a) (sn (Fin.cons j y) b) =
      site m η v a b ∘ₗ word m η v (Fin.cons i x : Bits (n+1)) (Fin.cons j y)
    unfold sn
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons, word_cons, word_cons]
    rw [show word m η v (Fin.snoc x a : Bits (n+1)) (Fin.snoc y b) = _ from ih x y]
    rfl

def K (η v : ℂ) (a b : Bool) (G : EndSpace m) :=
  (scalar m η v)⁻¹ • localAction η v G a b

theorem action_sn (x y : Bits n) (a b : Bool) (G : EndSpace m) :
    action m η v (sn x a) (sn y b) G = K η v a b (action m η v x y G) := by
  unfold action
  rw [word_sn,LinearMap.comp_apply,pow_succ,_root_.mul_inv_rev,← smul_smul,←map_smul]
  rfl

def gram (J : EndSpace m → EndSpace m → Mat I) (η v : ℂ) (G : EndSpace m)
    (y z : Bits n) : Mat I := ∑ x, J (action m η v x y G) (action m η v x z G)

structure Identity (η v : ℂ) (J : EndSpace m → EndSpace m → Mat I)
    (W : Bool → Bool → Mat I) : Prop where
  unit : ∀ b c, ∑ d, W b d * (W c d)ᴴ = if b=c then 1 else 0
  intertwine : ∀ Z Y b c, ∑ a, J (K η v a b Z) (K η v a c Y) =
    ∑ d, W b d * J Z Y * (W c d)ᴴ

variable {J : EndSpace m → EndSpace m → Mat I} {W : Bool → Bool → Mat I}

theorem Identity.recursion (h : Identity η v J W) (G : EndSpace m) (y z : Bits n)
    (b c : Bool) :
    gram J η v G (sn y b) (sn z c) = ∑ d, W b d * gram J η v G y z * (W c d)ᴴ := by
  unfold gram
  rw [sn_sum]
  simp only [action_sn,h.intertwine,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Identity.test (h : Identity η v J W) (G : EndSpace m) (r : Bits n → I → ℂ) :
    (∑ y, ∑ z, val (gram J η v G y z) (r y) (r z)).re ≤
    ‖J G G‖ * ∑ y, (val 1 (r y) (r y)).re := by
  induction n with
  | zero =>
    simp [gram,action,word]
    exact val_le _ _
  | succ n ih =>
    let x (y : Bits n) (b : Bool) := r (sn y b)
    let t (d : Bool) (y : Bits n) := stepVec W (x y) d
    have hs (y z : Bits n) :
        ∑ b, ∑ c, val (gram J η v G (sn y b) (sn z c)) (x y b) (x z c) =
          ∑ d, val (gram J η v G y z) (t d y) (t d z) := by
      simp only [h.recursion]
      exact step_id W _ (x y) (x z)
    have he (y : Bits n) : (∑ b, ∑ z, val (gram J η v G (sn y b) z) (x y b) (r z)) =
        ∑ d, ∑ z : Bits n, val (gram J η v G y z) (t d y) (t d z) := by
      simp_rw [sn_sum (n:=n)]
      rw [Finset.sum_comm]
      exact (sum_congr rfl (fun z _ => hs y z)).trans Finset.sum_comm
    rw [sn_sum]
    change (∑ y : Bits n, ∑ b, ∑ z, val (gram J η v G (sn y b) z) (x y b) (r z)).re ≤ _
    simp_rw [he]
    rw [Finset.sum_comm,Complex.re_sum]
    apply (sum_le_sum (s:=univ) (fun d _ => ih (t d))).trans_eq
    rw [← Finset.mul_sum, Finset.sum_comm, sn_sum (n:=n) (f:=fun y => (val 1 (r y) (r y)).re)]
    exact congrArg _ (sum_congr rfl fun y _ => step_energy h.unit (x y))

theorem Identity.test_trace (h : Identity η v J W) (G : EndSpace m) (r : Bits n → ℂ) :
    (∑ y, ∑ z, conj (r y) * r z * (gram J η v G y z).trace).re ≤
    Fintype.card I * ‖J G G‖ * ∑ y, ‖r y‖^2 := by
  have hi (i : I) :
      (∑ y, ∑ z, conj (r y) * r z * (gram J η v G y z) i i).re ≤
        ‖J G G‖ * ∑ y, ‖r y‖^2 := by
    simpa only [single_val, Matrix.one_apply_eq,mul_one,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] using h.test G (fun y => Pi.single i (r y))
  have he := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← Complex.re_sum,Finset.sum_comm,Finset.sum_const,card_univ,nsmul_eq_mul,
    ←mul_assoc] at he
  apply le_trans (le_of_eq _) he
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i z =>
    conj (r y) * r z * (gram J η v G y z) i i)]
  simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum]

def wordOutput (η v : ℂ) (G : EndSpace m) (r : Bits n → ℂ) (x : Bits n) :=
  ∑ y, r y • action m η v x y G

theorem Identity.out_le (h : Identity η v J W) (hl : LinearTrace J) (G : EndSpace m)
    (r : Bits n → ℂ) :
    ∑ x, (J (wordOutput η v G r x) (wordOutput η v G r x)).trace.re ≤
    Fintype.card I * ‖J G G‖ * ∑ y, ‖r y‖^2 := by
  rw [← Complex.re_sum]
  apply le_trans (le_of_eq _) (h.test_trace G r)
  simp only [wordOutput,hl n r,gram,trace_sum,Finset.mul_sum]
  apply congrArg Complex.re
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun y _ => Finset.sum_comm)

theorem Identity.coordinate (h : Identity η v J W) (hl : LinearTrace J) (G : EndSpace m)
    {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ (Z : EndSpace m) i j, ‖Z i j‖ ^ 2 ≤ C * (J Z Z).trace.re)
    (p : Equiv.Perm (Fin n)) (i j : Fin (m+1)) :
    ‖(Matrix.of fun x y => action m η v (words p x) (words p y) G i j : Physical n)‖ ≤
      Real.sqrt (C * (Fintype.card I * ‖J G G‖)) := by
  let A : Physical n := Matrix.of fun x y => action m η v (words p x) (words p y) G i j
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  let r : Bits n → ℂ := fun z => u.ofLp ((words p).symm z)
  have he (x : Bits n) : (A *ᵥ u.ofLp) x = wordOutput η v G r (words p x) i j := by
    rw [wordOutput,← Equiv.sum_comp (words p)]
    simp [Matrix.sum_apply,r,A,Matrix.mulVec,dotProduct,mul_comm]
  change ‖(EuclideanSpace.equiv _ ℂ).symm (A *ᵥ u.ofLp)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change ∑ x, ‖(A *ᵥ u.ofLp) x‖^2 ≤ _
  simp_rw [he]
  rw [Equiv.sum_comp (words p) (fun x => ‖wordOutput η v G r x i j‖^2)]
  apply (sum_le_sum (s:=univ) (fun x _ => hp (wordOutput η v G r x) i j)).trans
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (h.out_le hl G r).trans_eq
  rw [Equiv.sum_comp (words p).symm (fun y => ‖u.ofLp y‖^2)]

#print axioms action_sn
#print axioms Identity.test
#print axioms Identity.coordinate
end XXZ.AnnalsGibbs.Product.Rational
end
