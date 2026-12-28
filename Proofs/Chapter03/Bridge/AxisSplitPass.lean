import Bridge.AxisDefs

/-!
Algebra of a matrix-product operator with a displacement (04_inversion.tex:282-318, for any local matrices).

`Laws H e f`: the local matrices H(a, s) are differentiable at s = 0, e is an eigenvector of the pass at s = 0 (the pass acts on e
as the identity of the chain), and ∑ f_i e_i = 1.  These are the only properties of the double pass that are used in
`Bridge.AxisSplitBulk`.  The files `StringsIX.OppFlux`, `OppFluxSplit`, `OppTwoCuts`, `OppIXCutSite` prove the same identities
for the hyperbolic weight.

* `derC`, `colC`, `trC`: the derivative of the pass of n sites minus n d times the pass, its contraction with e, and with e and f;
  `resR`: the pass at s = 0 without its scalar part e_i row_j;
* `passR_add`, `derC_add`, `colC_add`, `trC_add`, `rowR_add`: cutting the chain into two parts;
* `cut_input`, `cut_output`, `rowR_sub`: the same with the scalar part split off;
* `derC_sum`, `der_norm`: the derivative is a sum over the sites, so its norm is O(n) if the pass is bounded uniformly in n.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs.Centered Gibbs.Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (chainK path transport diffF fullF prependId Both chainError wordSite atCut
  path_length path_join chainK_nil chainK_cons chainK_append chainK_singleton chainError_append chainError_sum wordSite_append
  wordSite_center norm_transport norm_atCut diffF_zero diffF_succ fullF_zero fullF_succ choose_cuts)

section Algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {n m : ℕ} {r : Bool} {d : ℂ}

/-- The derivative of the pass of n sites minus n d times the pass. -/
def derC (H : Letter → ℂ → Matrix ι ι ℂ) (d : ℂ) (n : ℕ) (r : Bool) (i j : ι) : Physical n :=
  derR H n r i j - ((n:ℂ)*d) • passR H n r 0 i j

/-- `derC` applied to the line e. -/
def colC (H : Letter → ℂ → Matrix ι ι ℂ) (e : ι → ℂ) (d : ℂ) (n : ℕ) (i : ι) : Physical n := ∑ j, e j • derC H d n false i j

/-- `derC` closed by e and f. -/
def trC (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (d : ℂ) (n : ℕ) : Physical n := ∑ i, f i • colC H e d n i

/-- The pass at s = 0 without its scalar part. -/
def resR (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (n : ℕ) (i j : ι) : Physical n :=
  passR H n false 0 i j - e i • rowR H f n j

/-- The properties of the double pass that are used below: the local matrices are differentiable at s = 0, e is an
eigenvector of the pass at s = 0, and f is dual to e. -/
structure Laws (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) : Prop where
  smooth : StringsIX.Returns.Smooth H
  unit : ∀ a, H a 0 *ᵥ e = if a.1 = a.2 then e else 0
  dual : ∑ i, f i * e i = 1

theorem derC_zero (n : ℕ) (r : Bool) (i j : ι) : derC H 0 n r i j = derR H n r i j := by simp [derC]
theorem colC_zero (n : ℕ) (i : ι) : colC H e 0 n i = colR H e n i := by simp only [colC,derC_zero,colR]
theorem trC_zero (n : ℕ) : trC H e f 0 n = traceR H e f n := by simp only [trC,colC_zero,traceR]

/-- The pass of n + m sites is the product of the passes of the two parts. -/
theorem passR_add (n m : ℕ) (r : Bool) (s : ℂ) (i j : ι) :
    passR H (n+m) r s i j = ∑ k, join r (passR H n r s k j) (passR H m r s i k) := by
  ext x y
  simp only [Matrix.sum_apply,join,Matrix.of_apply,passR]
  rw [path_join,chainK_append,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem derC_apply (d : ℂ) (n : ℕ) (r : Bool) (i j : ι) (x y : Bits n) :
    derC H d n r i j x y = chainError H d (path r x y) i j := by
  simp only [derC,derR,chainError,derivM,Matrix.sub_apply,Matrix.smul_apply,path_length,passR,Matrix.of_apply]

/-- The Leibniz rule at a cut. -/
theorem derC_add (hs : StringsIX.Returns.Smooth H) (d : ℂ) (n m : ℕ) (r : Bool) (i j : ι) :
    derC H d (n+m) r i j =
      (∑ a, join r (derC H d n r a j) (passR H m r 0 i a)) +
      (∑ a, join r (passR H n r 0 a j) (derC H d m r i a)) := by
  ext x y
  simp only [Matrix.add_apply,Matrix.sum_apply,join,Matrix.of_apply,passR,derC_apply]
  rw [path_join,chainError_append hs,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  exact congrArg₂ (·+·) (sum_congr rfl fun _ _ => mul_comm _ _) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem chain_unit (h : ∀ a, H a 0 *ᵥ e = if a.1 = a.2 then e else 0) (w : List Letter) :
    chainK H w 0 *ᵥ e = if ∀ a ∈ w, a.1 = a.2 then e else 0 := by
  induction w with
  | nil => simp [chainK_nil]
  | cons a w ih =>
    rw [chainK_cons,← Matrix.mulVec_mulVec,h a]
    by_cases ha : a.1 = a.2
    · rw [ite_eq_left ha,ih]
      simp [ha]
    · rw [ite_eq_right ha,Matrix.mulVec_zero,ite_eq_right]
      simp [ha]

theorem path_eq (r : Bool) (x y : Bits n) : (∀ a ∈ path r x y, a.1 = a.2) ↔ x = y := by
  rw [path,StringsIX.Resonance.Opp.line,List.forall_mem_ofFn_iff,← (words (order r n)).injective.eq_iff]
  exact funext_iff.symm

/-- The pass at s = 0 acts on the line e as the identity of the chain. -/
theorem pass_unit (h : Laws H e f) (n : ℕ) (r : Bool) (i : ι) :
    ∑ j, e j • passR H n r 0 i j = e i • (1 : Physical n) := by
  ext x y
  have h1 := congrFun (chain_unit h.unit (path r x y)) i
  simp only [path_eq] at h1
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passR,Matrix.of_apply,Matrix.one_apply]
  rw [show (∑ j, e j * chainK H (path r x y) 0 i j) = (chainK H (path r x y) 0 *ᵥ e) i from
    sum_congr rfl fun j _ => mul_comm _ _,h1]
  split_ifs <;> simp

theorem rowR_unit (h : Laws H e f) (n : ℕ) : ∑ j, e j • rowR H f n j = 1 := by
  simp only [rowR,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_comm (e _),← Finset.smul_sum,pass_unit h]
  simp only [smul_smul,← Finset.sum_smul,h.dual,one_smul]

/-- The closed pass is the identity at s = 0. -/
theorem closedR_zero (h : Laws H e f) (n : ℕ) : closedR H e f n 0 = 1 := by
  simp only [closedR,pass_unit h,smul_smul,← Finset.sum_smul,h.dual,one_smul]

theorem derC_shift (d : ℂ) (n : ℕ) (r : Bool) (i j : ι) :
    derC H d n r i j = derC H 0 n r i j - ((n:ℂ)*d) • passR H n r 0 i j := by rw [derC_zero,derC]

theorem colC_shift (h : Laws H e f) (d : ℂ) (n : ℕ) (i : ι) :
    colC H e d n i = colC H e 0 n i - ((n:ℂ)*d) • e i • (1:Physical n) := by
  unfold colC
  rw [← pass_unit h n false i,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [derC_shift d,smul_sub,smul_comm]

theorem trC_shift (h : Laws H e f) (d : ℂ) (n : ℕ) :
    trC H e f d n = traceR H e f n - ((n:ℂ)*d) • (1:Physical n) := by
  rw [← trC_zero]
  simp only [trC,colC_shift h d,smul_sub,Finset.sum_sub_distrib]
  congr 1
  calc
    _ = ((n:ℂ)*d) • (∑ i, f i • e i • (1:Physical n)) := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    _ = _ := by simp only [smul_smul,← Finset.sum_smul,h.dual,one_smul]

theorem colC_add (h : Laws H e f) (d : ℂ) (n m : ℕ) (i : ι) :
    colC H e d (n+m) i =
      (∑ j, join false (colC H e d n j) (passR H m false 0 i j)) + join false (1 : Physical n) (colC H e d m i) := by
  ext x y
  let a := Product.first false n m x
  let b := Product.first false n m y
  have h1 (j : ι) : (∑ t, e t * passR H n false 0 j t a b) = e j * (1 : Physical n) a b := by
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
      congrArg (fun A : Physical n => A a b) (pass_unit h n false j)
  simp only [colC,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    derC_add h.smooth,Matrix.add_apply,join,Matrix.of_apply,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [h1]
  ring

theorem trC_add (h : Laws H e f) (d : ℂ) (n m : ℕ) :
    trC H e f d (n+m) =
      (∑ j, join false (colC H e d n j) (rowR H f m j)) + join false (1:Physical n) (trC H e f d m) := by
  ext x y
  simp only [trC,colC_add h,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,join,Matrix.of_apply,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,rowR]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem rowR_add (n m : ℕ) (j : ι) :
    rowR H f (n+m) j = ∑ a, join false (passR H n false 0 a j) (rowR H f m a) := by
  ext x y
  simp only [rowR,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passR_add,
    join,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- The derivative at a cut after the first m sites, with the scalar part of the first pass split off. -/
theorem cut_input (hs : StringsIX.Returns.Smooth H) (d : ℂ) (m n : ℕ) (i j : ι) :
    derC H d (m+n) false i j =
      (∑ a, join false (derC H d m false a j) (passR H n false 0 i a)) +
      (∑ a, join false (resR H e f m a j) (derC H d n false i a)) +
      join false (rowR H f m j) (colC H e d n i) := by
  rw [derC_add hs,add_assoc]
  congr 1
  ext x y
  simp only [Matrix.sum_apply,join,Matrix.of_apply,Matrix.add_apply,
    resR,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    colC,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- The derivative applied to e, at a cut before the last m sites, with the scalar part of the last pass split off. -/
theorem cut_output (h : Laws H e f) (d : ℂ) (n m : ℕ) (i : ι) :
    colC H e d (n+m) i =
      (∑ j, join false (colC H e d n j) (resR H e f m i j)) +
      join false (1:Physical n) (colC H e d m i - e i • trC H e f d m) +
      e i • trC H e f d (n+m) := by
  rw [colC_add h,trC_add h]
  ext x y
  simp only [Matrix.sum_apply,Matrix.add_apply,join,Matrix.of_apply,
    resR,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib]
  have e0 {I : Type} [Fintype I] (a b : I → ℂ) (v : ℂ) :
      (∑ j, a j * (v * b j)) = v * ∑ j, a j * b j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e0 (fun j => colC H e d n j (Product.first false n m x) (Product.first false n m y))
    (fun j => rowR H f m j (Product.last false n m x) (Product.last false n m y)) (e i)]
  ring

/-- The left row of n + m sites differs from that of the first n sites by a term with the residual pass of n sites. -/
theorem rowR_sub (h : Laws H e f) (n m : ℕ) (j : ι) :
    rowR H f (n+m) j - join false (rowR H f n j) (1:Physical m) =
      ∑ a, join false (resR H e f n a j) (rowR H f m a) := by
  rw [rowR_add n m j,← rowR_unit h m]
  ext x y
  simp only [join,Matrix.of_apply,Matrix.sub_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [resR,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-! The derivative as a sum over the sites. -/

/-- The term of the derivative at the site x. -/
def siteR (H : Letter → ℂ → Matrix ι ι ℂ) (d : ℂ) (n : ℕ) (r : Bool) (i j : ι) (x : Fin n) : Physical n :=
  ∑ a, ∑ b, atCut r x (passR H x.val r 0 a j) (derC H d 1 r b a) (passR H (n-x.val-1) r 0 i b)

private theorem three_segments (p q : ℕ) (d : ℂ) (r : Bool) (i j : ι) (x y : Bits (p+1+q)) :
    (∑ a, ∑ b, join r (join r (passR H p r 0 a j) (derC H d 1 r b a)) (passR H q r 0 i b)) x y =
      wordSite H d (path r x y) p i j := by
  let x₁ := Product.first r (p+1) q x
  let y₁ := Product.first r (p+1) q y
  let A := path r (Product.first r p 1 x₁) (Product.first r p 1 y₁)
  let B := path r (Product.last r p 1 x₁) (Product.last r p 1 y₁)
  let C := path r (Product.last r (p+1) q x) (Product.last r (p+1) q y)
  have ha : A.length = p := path_length _ _ _
  have hb : B.length = 1 := path_length _ _ _
  have he : path r x y = A++B++C := by
    rw [path_join (n:=p+1) (m:=q),path_join (n:=p) (m:=1)]
  have hw := wordSite_append H d A B C hb
  rw [ha] at hw
  rw [he,hw]
  simp only [Matrix.sum_apply,join,Matrix.of_apply,passR,derC_apply]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  dsimp only [A,B,C,x₁,y₁]
  ring

private theorem transport_segments (p q n : ℕ) (d : ℂ) (r : Bool) (i j : ι) (h : p+1+q=n) (x y : Bits n) :
    (∑ a, ∑ b, transport h (join r (join r (passR H p r 0 a j) (derC H d 1 r b a)) (passR H q r 0 i b))) x y =
      wordSite H d (path r x y) p i j := by
  subst n
  exact three_segments p q d r i j x y

theorem site_entry (n : ℕ) (d : ℂ) (r : Bool) (i j : ι) (k : Fin n) (x y : Bits n) :
    siteR H d n r i j k x y = wordSite H d (path r x y) k.val i j :=
  transport_segments k.val (n-k.val-1) n d r i j (by omega) x y

theorem site_center (n : ℕ) (d : ℂ) (r : Bool) (i j : ι) (k : Fin n) :
    siteR H d n r i j k = siteR H 0 n r i j k - d • passR H n r 0 i j := by
  ext x y
  have hk : k.val < (path r x y).length := by rw [path_length]; exact k.isLt
  rw [Matrix.sub_apply,Matrix.smul_apply,site_entry,site_entry,wordSite_center _ d _ hk]
  rfl

/-- The derivative is the sum of the terms at the n sites. -/
theorem derC_sum (hs : StringsIX.Returns.Smooth H) (n : ℕ) (d : ℂ) (r : Bool) (i j : ι) :
    derC H d n r i j = ∑ k, siteR H d n r i j k := by
  ext x y
  rw [derC_apply,chainError_sum d hs,path_length]
  simp only [Matrix.sum_apply,site_entry]
  exact (Fin.sum_univ_eq_sum_range (fun k => wordSite H d (path r x y) k i j) n).symm

/-- A bound of all these terms, for a pass bounded by C. -/
def siteCost (H : Letter → ℂ → Matrix ι ι ℂ) (r : Bool) (C : ℝ) := C * (∑ a, ∑ b, ‖derC H 0 1 r b a‖) * C

theorem siteCost_nonneg (H : Letter → ℂ → Matrix ι ι ℂ) (r : Bool) (C : ℝ) : 0 ≤ siteCost H r C := by
  rw [siteCost,mul_right_comm,← sq]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)

variable {C : ℝ}

theorem site_raw_bound (h : ∀ n i j, ‖passR H n r 0 i j‖ ≤ C) (n : ℕ) (i j : ι) (x : Fin n) :
    ‖siteR H 0 n r i j x‖ ≤ siteCost H r C := by
  have hC := (norm_nonneg _).trans (h n i j)
  rw [siteR]
  simp only [siteCost,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  exact (norm_atCut _ _ _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (h x.val a j) (norm_nonneg _))
    (h (n-x.val-1) i b) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))

theorem site_bound (h : ∀ n i j, ‖passR H n r 0 i j‖ ≤ C) (n : ℕ) (d : ℂ) (i j : ι) (x : Fin n) :
    ‖siteR H d n r i j x‖ ≤ siteCost H r C + ‖d‖*C := by
  rw [site_center]
  refine (norm_sub_le _ _).trans (add_le_add (site_raw_bound h n i j x) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h n i j) (norm_nonneg _)

/-- The centred derivative of the pass of n sites is O(n) in norm. -/
theorem der_norm (hs : StringsIX.Returns.Smooth H) (hc : 0 ≤ C) (h : ∀ n i j, ‖passR H n r 0 i j‖ ≤ C) (n : ℕ) (d : ℂ)
    (i j : ι) :
    ‖derC H d n r i j‖ ≤ (siteCost H r C + C) * (1+‖d‖) * n := by
  rw [derC_sum hs]
  have ht := (norm_sum_le Finset.univ _).trans (sum_le_sum fun x _ => site_bound h n d i j x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine ht.trans ?_
  rw [mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg d,siteCost_nonneg H r C]) (Nat.cast_nonneg _)

end Algebra

#print axioms trC_add
#print axioms cut_input
#print axioms cut_output
#print axioms rowR_sub
#print axioms der_norm
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
