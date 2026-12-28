import XXZ.PhaseThreeShapeCost
import XXZ.PhaseThreePrimitiveTable
import XXZ.PhaseThreeNearMatrix

/-! Asymptotic estimates along a single sequence tending to zero.
The exponent can be real. When a function is a nonzero polynomial,
the estimate implies the corresponding bound on natTrailingDegree. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Asymptotics Polynomial Step61.Fixed.Comparison

structure Sequence where
  q : ℕ → ℂ
  ne : ∀ i, q i ≠ 0
  limit : Tendsto q atTop (𝓝 0)

def Bound (q : Sequence) (f : ℕ → ℂ) (d : ℝ) :=
  f =O[atTop] (fun i => ‖q.q i‖ ^ d)

namespace Bound
variable {q : Sequence} {f g : ℕ → ℂ} {a b : ℝ}

theorem mono (hf : Bound q f a) (h : b ≤ a) : Bound q f b := by
  have hl : Tendsto (fun i => ‖q.q i‖) atTop (𝓝 0) := by simpa using q.limit.norm
  apply IsBigO.trans hf
  apply IsBigO.of_bound'
  filter_upwards [hl.eventually_le_const zero_lt_one] with i hi
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  exact rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (q.ne i)) hi h

theorem congr (hf : Bound q f a) (e : f =ᶠ[atTop] g) : Bound q g a :=
  IsBigO.congr' hf e .rfl

theorem const (q : Sequence) (c : ℂ) : Bound q (fun _ => c) 0 := by
  simp only [Bound,rpow_zero]
  exact isBigO_const_one ℝ c _

theorem zero (q : Sequence) (d : ℝ) : Bound q (fun _ => 0) d := isBigO_zero _ _

theorem mul (hf : Bound q f a) (hg : Bound q g b) : Bound q (fun i => f i*g i) (a+b) :=
  (IsBigO.mul hf hg).congr_right fun i => (rpow_add (norm_pos_iff.mpr (q.ne i)) a b).symm

theorem bounded_mul (hf : Bound q f 0) (hg : Bound q g b) : Bound q (fun i => f i*g i) b := by
  simpa only [zero_add] using hf.mul hg

theorem pow (hf : Bound q f a) (k : ℕ) : Bound q (fun i => f i ^ k) ((k:ℝ)*a) :=
  (IsBigO.pow hf k).congr_right fun i => by
    rw [mul_comm (k:ℝ),rpow_mul_natCast (norm_nonneg _)]

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ) (hF : ∀ j ∈ s, Bound q (F j) a) :
    Bound q (fun i => ∑ j ∈ s, F j i) a :=
  (IsBigO.sum (A := F) hF).congr_left fun i => by simp only [Finset.sum_apply]

theorem prod {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ) (d : ι → ℝ)
    (hF : ∀ j ∈ s, Bound q (F j) (d j)) :
    Bound q (fun i => ∏ j ∈ s, F j i) (∑ j ∈ s, d j) := by
  have h := IsBigO.finsetProd (f := F) (g := fun j i => ‖q.q i‖ ^ d j) hF
  exact h.congr_right fun i => (rpow_sum_of_pos (norm_pos_iff.mpr (q.ne i)) d s).symm

theorem divide (hf : Bound q f a) (k : ℕ) :
    Bound q (fun i => f i / q.q i ^ k) (a-k) := by
  have hu : Bound q (fun i => (q.q i ^ k)⁻¹) (-(k:ℝ)) := by
    apply IsBigO.of_bound'
    filter_upwards with i
    rw [norm_inv,norm_pow,Real.norm_eq_abs,rpow_neg (norm_nonneg _),rpow_natCast,
      abs_of_nonneg (by positivity : 0 ≤ (‖q.q i‖^k)⁻¹)]
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using hf.mul hu

theorem trailing {P : ℤ[X]} (hp : P ≠ 0)
    (hf : Bound q (fun i => numericC (q.q i) P) a) : a ≤ P.natTrailingDegree := by
  by_contra! he
  have hl : Tendsto (fun i => ‖q.q i‖) atTop (𝓝 0) := by simpa using q.limit.norm
  have hz := IsBigO.trans_tendsto (hf.divide P.natTrailingDegree)
    (hl.rpow_const_nhds_zero (sub_pos.mpr he))
  have hn : (P.trailingCoeff:ℂ) ≠ 0 := by exact_mod_cast trailingCoeff_ne_zero.mpr hp
  exact hn (tendsto_nhds_unique (limit_trailing P q.limit q.ne) hz)

end Bound

end XXZ.Step42.Shape

/-! Form (6) after collecting identical monomials within a column.
Rows of the wrong size vanish because there are no fillings.
Powers of E and b can be included in the bounded coefficients. -/

namespace XXZ.Step42.Shape

open Step33 Step22 Step61.Fixed.Comparison

variable {n H : ℕ} {p : Profile n H} {q : Sequence}

def fillings {L : ℕ} (s : Finset (Fin L)) (a : ℕ) :
    Finset (Fin L → Finset (Fin a)) := by
  classical
  exact univ.filter (Fills s)

/-- After collecting equal column sets the coefficient can include a
multiplicity. Allowing arbitrary bounded coefficients here weakens (6)
while leaving the size of the common family of vectors unchanged. -/
def Entry (q : Sequence) {L a : ℕ} (s : Finset (Fin L))
    (x : Fin a → ℕ → ℂ) (v : ℕ → ℂ) : Prop :=
  ∃ c : (Fin L → Finset (Fin a)) → ℕ → ℂ,
    (∀ T ∈ fillings s a, Bound q (c T) 0) ∧
    ∀ᶠ i in atTop, v i = ∑ T ∈ fillings s a, c T i * ∏ j, x j i ^ count T j

/-- Shape columns are common to the whole matrix. The right summand
of Tag allows a separate high-order remainder for every input column. -/
structure Expansion (p : Profile n H) (q : Sequence) (Z : ℕ → Sq n ℂ) where
  x : ∀ w, Fin (p.a w) → ℕ → ℂ
  roots : ∀ w j, Bound q (x w j) (p.rootCost w j)
  vector : Tag n H → Word n → ℕ → ℂ
  shape : ∀ u : Label (2*n) H, ∀ w, Entry q u.1 (x w) (vector (.inl u) w)
  error : ∀ v : Word n, ∀ w, Bound q (vector (.inr v) w) ((H+3:ℝ) * lengthR n^2)
  coeff : Word n → Tag n H → ℕ → ℂ
  bounded : ∀ k t, Bound q (coeff k t) 0
  span : ∀ᶠ i in atTop, ∀ w k, Z i w k = ∑ t, coeff k t i * vector t w i

namespace Expansion
variable {Z : ℕ → Sq n ℂ} (e : Expansion p q Z)

private theorem label_cost (w : Word n) (u : Label (2*n) H)
    {T : Fin (2*n) → Finset (Fin (p.a w))} (ht : Fills u.1 T)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    p.charge δ w (.inl u) ≤ ∑ j, (count T j:ℝ)*p.rootCost w j := by
  have hm : Sum.inl u ∈ rejected n H δ ↔ u.1 ∈ exceptional (2*n) δ := by
    simp [rejected,bad]
  simp only [Profile.charge,hm]
  split
  · have hpos : 0 ≤ (H+1:ℝ)*δ*lengthR n^2 := by positivity
    refine le_trans (b := (0:ℝ)) ?_ ?_
    · linarith only [hpos,p.row_upper w]
    exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (p.rootCost_nonneg w j)
  · next hs =>
      rw [sub_zero]
      exact p.cost hδ hs w ht

theorem entry (w : Word n) (t : Tag n H) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bound q (e.vector t w) (p.charge δ w t) := by
  classical
  cases t with
  | inl u =>
    obtain ⟨c,hc,he⟩ := e.shape u w
    refine Bound.congr (Bound.sum (fillings u.1 (p.a w))
      (fun T i => c T i * ∏ j, e.x w j i ^ count T j) ?_) (EventuallyEq.symm he)
    intro T hT
    apply (hc T hT).bounded_mul
    have ht : Fills u.1 T := (mem_filter.mp hT).2
    exact (Bound.prod univ (fun j i => e.x w j i ^ count T j)
      (fun j => (count T j:ℝ)*p.rootCost w j)
      (fun j _ => (e.roots w j).pow _)).mono (label_cost w u ht hδ)
  | inr v =>
    apply (e.error v w).mono
    simp only [Profile.charge,rejected,mem_image,reduceCtorEq,and_false,exists_false,ite_false]
    have hpos : 0 ≤ (H+1:ℝ)*δ*lengthR n^2 := by positivity
    linarith only [hpos,p.row_upper w,sq_nonneg (lengthR n)]

end Expansion
end XXZ.Step42.Shape

/-! Expand columns first, then permutations. The multilinear expansion
generalizes PhaseThreeWedgeRows.det_rows_sum to complex columns and
the larger index set in Step 42 (6). -/

namespace XXZ.Step42.Shape

open Step33 Step61.Fixed.Comparison

namespace Expansion
variable {n H : ℕ} {p : Profile n H} {q : Sequence} {Z : ℕ → Sq n ℂ}
variable (e : Expansion p q Z)

def selected (f : Word n → Tag n H) (i : ℕ) : Sq n ℂ :=
  Matrix.of fun w k => e.vector (f k) w i

theorem det_expand :
    ∀ᶠ i in atTop, (Z i).det =
      ∑ f : Word n → Tag n H,
        (∏ k, e.coeff k (f k) i) * (e.selected f i).det := by
  filter_upwards [e.span] with i hi
  let g (k : Word n) (t : Tag n H) (w : Word n) := e.coeff k t i * e.vector t w i
  have h : (Z i).transpose = Matrix.of fun k => ∑ t, g k t := by
    ext k w
    simp [g,hi]
  rw [← Matrix.det_transpose,h]
  have he := (Matrix.detRowAlternating (n := Word n) (R := ℂ)).toMultilinearMap.map_sum
    (α := fun _ => Tag n H) g
  refine he.trans ?_
  refine sum_congr rfl fun f _ => ?_
  rw [← Matrix.det_transpose (e.selected f i)]
  exact Matrix.det_mul_column (fun k => e.coeff k (f k) i) (e.selected f i).transpose

theorem selected_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ((rejected n H δ).card : ℝ) ≤ δ * dimR n)
    (f : Word n → Tag n H) :
    Bound q (fun i => (e.selected f i).det) (target n H (4*(H+1:ℝ)*δ)) := by
  by_cases hf : Function.Injective f
  · simp only [Matrix.det_apply']
    refine Bound.sum univ (fun σ i => ((Equiv.Perm.sign σ:ℤ):ℂ) *
      ∏ w, e.selected f i (σ w) w) ?_
    intro σ _
    apply (Bound.const q _).bounded_mul
    apply Bound.mono _ (p.permutation δ σ f hf he)
    exact Bound.prod univ (fun w => e.vector (f w) (σ w))
      (fun w => p.charge δ (σ w) (f w)) fun w _ => e.entry _ _ hδ
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hf
  refine (Bound.zero q _).congr (.of_forall fun i => Eq.symm ?_)
  exact Matrix.det_zero_of_column_eq hne (fun w => by simp [selected,hab])

include e in
theorem det_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ((rejected n H δ).card : ℝ) ≤ δ * dimR n) :
    Bound q (fun i => (Z i).det) (target n H (4*(H+1:ℝ)*δ)) := by
  apply Bound.congr _ (EventuallyEq.symm e.det_expand)
  refine Bound.sum univ (fun f i =>
    (∏ k, e.coeff k (f k) i) * (e.selected f i).det) ?_
  intro f _
  have hc := Bound.prod univ (fun k => e.coeff k (f k)) (fun _ => 0)
    (fun k _ => e.bounded k (f k))
  rw [sum_const_zero] at hc
  exact hc.bounded_mul (e.selected_bound hδ he f)

end Expansion

end XXZ.Step42.Shape

/-! Step 42 (5). Lift the actual word family to the transfer
eigenvalue matrix of the prescribed weight. -/

namespace XXZ.Step42.Shape

open Step37 Step33 Step22 Step61.Fixed Step61.Fixed.Comparison
open Arithmetic Arithmetic.Near Polynomial Matrix

def number (n : ℕ) : Word n ≃ WordIndex n :=
  Fintype.equivOfCardEq (by rw [index_card]; exact sector_card _ _)

variable {n H : ℕ}

/-- Joint eigenvalues of the actual coefficient matrices at x = q+q⁻¹. -/
def Joint (q : ℂ) (τ : Word n → ℕ → ℂ) : Prop :=
  ∃ v : Module.Basis (Word n) ℂ (Word n → ℂ),
    ∀ w k, opC n k q *ᵥ v w = τ w k • v w

theorem joint_exists (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : Word n → ℕ → ℂ, Joint (Complex.exp (-(η:ℂ))) τ := by
  obtain ⟨v,_,_,hv,_⟩ := real_basis_wronskian n hη
  have hx : ((2*Real.cosh η : ℝ) : ℂ) =
      Complex.exp (-(η:ℂ)) + (Complex.exp (-(η:ℂ)))⁻¹ := by
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh,
      Complex.two_cosh,← Complex.exp_neg,neg_neg,add_comm]
  rw [hx] at hv
  have hh (w : Word n) (k : ℕ) : ∃ c : ℂ,
      opC n k (Complex.exp (-(η:ℂ))) *ᵥ v w = c • v w :=
    hv _ (Algebra.subset_adjoin ⟨k,rfl⟩) w
  choose τ ht using hh
  exact ⟨τ,v,ht⟩

def matrix (l : WordIndex n → List ℕ) (q : ℂ) (τ : Word n → ℕ → ℂ) : Sq n ℂ :=
  Matrix.of fun w k => q^(l (number n k)).sum * ((l (number n k)).map (τ w)).prod

theorem gram_degree (l : WordIndex n → List ℕ) :
    (integralGram l).natDegree ≤ twiceWeight l := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
    (by exact Int.cast_injective),integralGram_map]
  exact Upper.gram_degree_sum _ _ fun i => Upper.product_degree_sum n (l i)

theorem Joint.gram (l : WordIndex n → List ℕ) {z : ℂ} (hz : z ≠ 0)
    {τ : Word n → ℕ → ℂ} (ht : Joint z τ) :
    numericC z (Comparison.lift (twiceWeight l) (integralGram l)) = (matrix l z τ).det^2 := by
  obtain ⟨v,hv⟩ := ht
  let B (k : WordIndex n) := ((l k).map fun j => opC n j z).prod
  let V : Sq n ℂ := Matrix.of (fun k w => ((l (number n k)).map (τ w)).prod)
  have hm (w : Word n) (s : List ℕ) :
      (s.map fun j => opC n j z).prod *ᵥ v w = (s.map (τ w)).prod • v w := by
    induction s with
    | nil => simp
    | cons j s ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← mulVec_mulVec,
        ih,mulVec_smul,hv,smul_smul,mul_comm (τ w j)]
  have hg : traceGram B = V.det^2 := by
    rw [← grm_traceGram_reindex B (number n)]
    exact gram_basis _ v V fun k w => hm w (l (number n k))
  have he : (matrix l z τ).det = z^(∑ k, (l k).sum) * V.det := by
    have ht := Matrix.det_mul_row (fun k => z^(l (number n k)).sum) V.transpose
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp (number n) (fun k => (l k).sum),det_transpose] at ht
    exact ht
  change (Comparison.lift (twiceWeight l) (integralGram l)).eval₂ (Int.castRingHom ℂ) z = _
  rw [← eval_map,map_lift,lift_eval_complex (natDegree_map_le.trans (gram_degree l)) hz]
  change z^twiceWeight l * (polyC (integralGram l)).eval (z+z⁻¹) = _
  rw [integralGram_eval,he,mul_pow,← pow_mul,mul_comm _ 2]
  exact congrArg (z^twiceWeight l * ·) hg

/-- Algebraic and spectral input remaining in (6) and (7).
The loss bound itself and the counting of exceptional shapes are
not included. A common sequence for different H is unnecessary. -/
def Input : Prop :=
  ∀ H : ℕ, ∀ᶠ n in atTop, ∀ l : WordIndex n → List ℕ, Allowed n l →
    ∃ (q : Sequence) (τ : ℕ → Word n → ℕ → ℂ) (p : Profile n H),
      (∀ i, Joint (q.q i) (τ i)) ∧
      Nonempty (Expansion p q (fun i => matrix l (q.q i) (τ i)))

theorem loss_of_input (h : Input) : Loss increment := by
  intro H ε hε
  let δ := ε / (4*(H+1:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h H,rejected_small H hδ] with n hn he
  intro l hl
  obtain ⟨q,τ,p,hτ,⟨e⟩⟩ := hn l hl
  have hd := (e.det_bound hδ.le he).pow 2
  have hh : Bound q (fun i => numericC (q.q i)
      (Comparison.lift (twiceWeight l) (integralGram l)))
      ((1/4 + (∑ k ∈ range H, increment n k^2) - ε)*scale n) := by
    rw [show (1/4 + (∑ k ∈ range H, increment n k^2) - ε)*scale n =
      (↑(2:ℕ):ℝ)*target n H (4*(H+1:ℝ)*δ) by
        rw [show 4*(H+1:ℝ)*δ = ε from mul_div_cancel₀ _ (by positivity)]
        unfold target
        push_cast
        ring]
    exact hd.congr (.of_forall fun i => ((hτ i).gram l (q.ne i)).symm)
  exact hh.trailing (lift_ne_zero (gram_degree l) hl.nonzero)

end XXZ.Step42.Shape
