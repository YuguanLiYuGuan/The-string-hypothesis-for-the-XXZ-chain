import Bridge.AxisSplitPass
import StringsIX.OppLength
import StringsIX.OppIXCutTrace

/-!
Bulk estimates for the derivative of a matrix-product operator (04_inversion.tex:282-318, for any local matrices).

Let H, e, f satisfy `Laws`, and let the pass be bounded in norm uniformly in the length, with a residual part `resR` whose
Hilbert-Schmidt norm in the Gibbs state of the free chain decays exponentially in the length.  `CapsR` collects the constants
(`capsR_of_decay`).

* `CapsR.increment`: the increments of the response `respR` in the length decay exponentially;
* `traceR_full`: the derivative of the closed pass is the sum of all translates of these increments;
* `CapsR.grow`: an O(√n) bound for the centred derivative of the closed pass gives the same bound for all entries of the centred
  derivative `derC` of the pass, by cutting off a segment of length about √n at both ends.

The files `StringsIX.OppCaps`, `OppIncrement`, `OppIncrBounds`, `OppTwoEst`, `OppLength`, `OppIXCutTrace` contain the same
estimates for the hyperbolic weight.
-/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (chainK path transport diffF fullF prependId Both atLength
  path_length path_join chainK_nil chainK_cons norm_transport diffF_zero diffF_succ fullF_zero fullF_succ fullF_range choose_cuts
  diffF_preserves transport_preserves sum_preserves down_join)

section Caps
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {n m k : ℕ}
  {b z w Δ B K δ : ℝ} {d : ℂ}

/-- The constants of a pass at one field w. -/
structure CapsR (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (b w Δ B K δ : ℝ) : Prop where
  pos : 0 < B
  kg : 0 < K
  dg : 0 < δ
  cut : Cut (rootAt b w Δ) K
  unit : ∀ i, ‖e i‖ ≤ B
  row : ∀ n i, ‖rowR H f n i‖ ≤ B
  norm : ∀ n i j, ‖passR H n false 0 i j‖ ≤ B
  res : ∀ n i j, Both (rootAt b w Δ) (resR H e f n i j) (B * Real.exp (-δ*n))
  der : ∀ n d i j, ‖derC H d n false i j‖ ≤ B * (1+‖d‖) * n
  col : ∀ n d i, ‖colC H e d n i‖ ≤ B * (1+‖d‖) * n
  tr : ∀ n d, ‖trC H e f d n‖ ≤ B * (1+‖d‖) * n

private theorem linear {κ : Type} [Fintype κ] (n : ℕ) (d : ℂ) (c : κ → ℂ)
    (X : κ → Physical n) (h : ∀ i, ‖X i‖ ≤ B * (1+‖d‖) * n) :
    ‖∑ i, c i • X i‖ ≤ ((∑ i, ‖c i‖) * B) * (1+‖d‖) * n := by
  rw [mul_assoc _ _ (1+‖d‖),mul_assoc _ _ (n:ℝ), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

/-- The constants exist near z if the pass is bounded and its residual part decays exponentially near z. -/
theorem capsR_of_decay (hl : Laws H e f) {R W g : ℝ} (hR : 0 < R) (hn : ∀ n i j, ‖passR H n false 0 i j‖ ≤ R)
    (hW : 0 < W) (hg : 0 < g)
    (hw : ∀ᶠ w in 𝓝 z, ∀ n i j, Both (rootAt b w Δ) (resR H e f n i j) (W * Real.exp (-g*n))) :
    ∃ B K δ : ℝ, ∀ᶠ w in 𝓝 z, CapsR H e f b w Δ B K δ := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size (continuous_const (y:=b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y:=Δ))
  let E := ∑ j, ‖e j‖
  let A := (∑ i, ‖f i‖) * R
  let V := siteCost H false R + R
  let Y := E * V
  let T := (∑ i, ‖f i‖) * Y
  have hE : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hR.le
  have hV : 0 ≤ V := add_nonneg (siteCost_nonneg _ _ _) hR.le
  have hY : 0 ≤ Y := mul_nonneg hE hV
  have hT : 0 ≤ T := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hY
  have hv (n : ℕ) (d : ℂ) (i j : ι) : ‖derC H d n false i j‖ ≤ V * (1+‖d‖) * n := der_norm hl.smooth hR.le hn n d i j
  have hY' (n : ℕ) (d : ℂ) (i : ι) : ‖colC H e d n i‖ ≤ Y * (1+‖d‖) * n := linear _ _ _ _ (hv n d i)
  have hT' (n : ℕ) (d : ℂ) : ‖trC H e f d n‖ ≤ T * (1+‖d‖) * n := linear _ _ _ _ (hY' n d)
  have hrow (n : ℕ) (j : ι) : ‖rowR H f n j‖ ≤ A := by
    simp only [A,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hn n i j) (norm_nonneg _)))
  let B := R+A+V+Y+T+E+W
  refine ⟨B,cutConstant J,g,?_⟩
  have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hw,hz] with w hw hz
  have hB : 0 < B := by unfold B; positivity
  refine ⟨hB,cutConstant_pos _,hg,xxz_cut (hJ ⟨w,hz⟩),fun i => ?_,fun n i => (hrow n i).trans (by unfold B; linarith),
    fun n i j => (hn n i j).trans (by unfold B; linarith),fun n i j => (hw n i j).le ?_,fun n d i j => ?_,fun n d i => ?_,
    fun n d => ?_⟩
  · exact (single_le_sum (f:=fun j => ‖e j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by unfold B; linarith)
  · exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (Real.exp_pos _).le
  · exact (hv n d i j).trans (by gcongr; unfold B; linarith)
  · exact (hY' n d i).trans (by gcongr; unfold B; linarith)
  · exact (hT' n d).trans (by gcongr; unfold B; linarith)

/-! ### Increments of the response -/

private theorem move_entry {m : ℕ} (h : m=n) (A : Physical m) (x y : Bits n) :
    transport h A x y = A (fun i => x (i.cast h)) (fun i => y (i.cast h)) := by
  subst n
  rfl

theorem step_resp (n : ℕ) :
    diffF (respR H e f) (n+1) =
    transport (Nat.add_comm 1 (n+1)) (∑ i, join false (colR H e 1 i)
      (rowR H f (n+1) i - join false (rowR H f n i) (1:Physical 1))) := by
  ext x y
  simp only [diffF_succ,respR,Matrix.sub_apply,move_entry,Matrix.sum_apply,join,Matrix.of_apply,Finset.sum_mul,mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  have h (z : Bits (n+1+1)) :
      Product.last false (n+1) 1 z = Product.last false n 1 (Product.last false 1 (n+1)
        (fun i => z (Fin.cast (Nat.add_comm 1 (n+1)) i))) := by
    funext a
    change z (a.natAdd (n+1)) = z (Fin.cast _ ((a.natAdd n).natAdd 1))
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd]
    omega
  rw [h x,h y]
  rfl

/-- An increment of the response contains a residual pass of its full interior length. -/
theorem step_resp_full (h : Laws H e f) (n : ℕ) :
    diffF (respR H e f) (n+1) =
    transport (Nat.add_comm 1 (n+1)) (∑ i, join false (colR H e 1 i)
      (∑ a, join false (resR H e f n a i) (rowR H f 1 a))) := by
  rw [step_resp]
  simp_rw [rowR_sub h]

/-- The number of auxiliary states. -/
def card (ι : Type) [Fintype ι] : ℝ := Fintype.card ι

variable [Nonempty ι]

lemma card_pos : 0 < card ι := by unfold card; positivity

theorem CapsR.firstCol (h : CapsR H e f b w Δ B K δ) (i : ι) : ‖colR H e 1 i‖ ≤ B := by
  rw [← colC_zero]
  simpa using h.col 1 0 i

theorem CapsR.resp (h : CapsR H e f b w Δ B K δ) (k : ℕ) : ‖respR H e f k‖ ≤ card ι * (B * B) := by
  rw [respR,norm_transport]
  refine (norm_sum_le _ _).trans ?_
  have eq : card ι * (B*B) = ∑ _ : ι, B * B := by simp [card]
  rw [eq]
  refine sum_le_sum fun i _ => (norm_join _ _ _).trans ?_
  exact mul_le_mul (h.firstCol i) (h.row k i) (norm_nonneg _) h.pos.le

theorem CapsR.diff_op (h : CapsR H e f b w Δ B K δ) (k : ℕ) :
    ‖diffF (respR H e f) k‖ ≤ 2 * (card ι * (B*B)) := by
  cases k with
  | zero =>
    rw [diffF_zero]
    exact (h.resp 0).trans (by linarith [card_pos (ι:=ι),norm_nonneg (respR H e f 0),h.resp 0])
  | succ n =>
    rw [diffF_succ,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h.resp _) ?_)
    exact (norm_join _ _ _).trans (by simpa using h.resp n)

/-- The constant in the bounds of the increments. -/
def incCost (ι : Type) [Fintype ι] (B K δ : ℝ) : ℝ :=
  2 * (card ι * (B*B)) + 2 * (card ι * (Real.sqrt K*B*(card ι * (Real.sqrt K*B*B)))) * Real.exp δ

/-- The increments of the response are bounded in norm and decay exponentially in the Hilbert-Schmidt norms. -/
theorem CapsR.increment (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f) (k : ℕ) :
    let A := diffF (respR H e f) k
    ‖A‖ ≤ incCost ι B K δ ∧
    freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ incCost ι B K δ * Real.exp (-δ*k) := by
  have hB := h.pos
  have hK := h.kg
  have hS := card_pos (ι:=ι)
  have hcost : 2 * (card ι * (B*B)) ≤ incCost ι B K δ := le_add_of_nonneg_right (by positivity)
  refine ⟨(h.diff_op k).trans hcost,?_⟩
  cases k with
  | zero =>
    rw [diffF_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    refine (Both.of_norm (b:=b) (z:=w) (Δ:=Δ) (h.resp 0)).cost.trans ((le_of_eq ?_).trans hcost)
    ring
  | succ n =>
    rw [step_resp_full hl]
    refine (Both.cast (Both.sum fun i => Both.attach (Both.of_norm (h.firstCol i))
      (Both.sum fun a => Both.attach (h.res n a i) (Both.of_norm (h.row 1 a))
        hK.le h.cut) hK.le h.cut) _).cost.trans ?_
    change 2 * (card ι * (Real.sqrt K*B*
      (card ι * (Real.sqrt K*(B*Real.exp (-δ*n))*B)))) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show 0 ≤ 2 * (card ι * (B*B)) by positivity))
      (Real.exp_pos _).le)
    rw [Nat.cast_succ,mul_assoc _ (Real.exp δ),← Real.exp_add,
      show δ + -δ * ((n:ℝ)+1) = -δ*n by ring]
    exact le_of_eq (by ring)

/-! ### Two cuts -/

variable {R J T : ℝ}

def outCostR (ι : Type) [Fintype ι] (B K J T : ℝ) : ℝ :=
  card ι * (Real.sqrt K * (B*J) * B) + Real.sqrt K * (B*J + B*(B*J)) + B*T

theorem CapsR.output (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hd : 1+‖d‖ ≤ J) (hm : (m:ℝ) ≤ R) (hk : k * Real.exp (-δ*m) ≤ R)
    (ht : Both (rootAt b w Δ) (trC H e f d (k+m)) (T * R)) (i : ι) :
    Both (rootAt b w Δ) (colC H e d (k+m) i) (outCostR ι B K J T * R) := by
  have hH : 0 < J := (by positivity : 0 < 1+‖d‖).trans_le hd
  have hB := h.pos
  have hS := card_pos (ι:=ι)
  have hK := h.kg
  have hcm : Both (rootAt b w Δ) (colC H e d m i) (B*J*R) :=
    Both.of_norm ((h.col m d i).trans (by gcongr))
  have htm : Both (rootAt b w Δ) (trC H e f d m) (B*J*R) :=
    Both.of_norm ((h.tr m d).trans (by gcongr))
  have hck (j : ι) : Both (rootAt b w Δ) (colC H e d k j) (B*J*k) :=
    Both.of_norm ((h.col k d j).trans (by gcongr))
  have hid : Both (rootAt b w Δ) (1:Physical k) 1 := Both.of_norm (by simp)
  rw [cut_output hl]
  refine (((Both.sum fun j => (hck j).attach (h.res m i j) hK.le h.cut).plus
    (hid.attach (hcm.minus (htm.scale (h.unit i))) hK.le h.cut)).plus
    (ht.scale (h.unit i))).le ?_
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ card ι * (Real.sqrt K*(B*J)*B) by positivity)
  unfold outCostR
  unfold card at he ⊢
  linarith only [he]

def twoCostR (ι : Type) [Fintype ι] (B K J T : ℝ) : ℝ :=
  card ι * (Real.sqrt K * (B*J) * B) + card ι * (Real.sqrt K * B * (B*J)) + Real.sqrt K * B * outCostR ι B K J T

theorem CapsR.two (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hd : 1+‖d‖ ≤ J) (hm : (m:ℝ) ≤ R) (hk : ((k+m:ℕ):ℝ) * Real.exp (-δ*m) ≤ R)
    (ht : Both (rootAt b w Δ) (trC H e f d (k+m)) (T * R)) (i j : ι) :
    Both (rootAt b w Δ) (derC H d (m+(k+m)) false i j) (twoCostR ι B K J T * R) := by
  have hH : 0 < J := (by positivity : 0 < 1+‖d‖).trans_le hd
  have hB := h.pos
  have hS := card_pos (ι:=ι)
  have hK := h.kg
  have h₀ : k * Real.exp (-δ*m) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k m) (Real.exp_pos _).le) hk
  have hc := h.output hl hd hm h₀ ht i
  have hdm (a : ι) : Both (rootAt b w Δ) (derC H d m false a j) (B*J*R) :=
    Both.of_norm ((h.der m d a j).trans (by gcongr))
  have hdn (a : ι) : Both (rootAt b w Δ) (derC H d (k+m) false i a) (B*J*((k+m:ℕ):ℝ)) :=
    Both.of_norm ((h.der (k+m) d i a).trans (by gcongr))
  rw [cut_input (e:=e) (f:=f) hl.smooth]
  refine (((Both.sum fun a => (hdm a).attach (Both.of_norm (h.norm _ _ _)) hK.le h.cut).plus
    (Both.sum fun a => (h.res m a j).attach (hdn a) hK.le h.cut)).plus
    ((Both.of_norm (h.row m j)).attach hc hK.le h.cut)).le ?_
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ card ι * (Real.sqrt K*B*(B*J)) by positivity)
  unfold twoCostR
  unfold card at he ⊢
  linarith only [he]

theorem CapsR.grow (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hd : 1+‖d‖ ≤ J) (hT : 0 < T)
    (ht : ∀ n : ℕ, Both (rootAt b w Δ) (trC H e f d n) (T * Real.sqrt (n+1)))
    (n : ℕ) (hn : 16 ≤ n) (i j : ι) :
    Both (rootAt b w Δ) (derC H d n false i j) (twoCostR ι B K J T * ((2+δ⁻¹) * Real.sqrt (n+1))) := by
  have hδ := h.dg
  obtain ⟨m,k,eq,hm,hk⟩ := choose_cuts hδ n hn
  rw [eq] at hm hk ⊢
  apply h.two hl hd hm hk _ i j
  refine (ht _).le (mul_le_mul_of_nonneg_left ?_ hT.le)
  nth_rw 1 [← one_mul (Real.sqrt _)]
  apply mul_le_mul (by linarith [inv_pos.mpr hδ]) _ (Real.sqrt_nonneg _) (by positivity)
  exact Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) _)

end Caps

/-! ### The closed pass as a sum of translates -/

section Trace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

theorem traceR_empty (h : Laws H e f) : traceR H e f 0 = 0 := by
  rw [← trC_zero]
  simp [trC,colC,derC_sum h.smooth]

private theorem transport_traceR {n m : ℕ} (h : n=m) : transport h (traceR H e f n) = traceR H e f m := by
  subst m
  rfl

private theorem transport_add {n m : ℕ} (h : n=m) (X Y : Physical n) :
    transport h (X+Y) = transport h X + transport h Y := by
  subst m
  rfl

theorem traceR_succ (h : Laws H e f) (n : ℕ) :
    traceR H e f (n+1) = prependId (traceR H e f n) + respR H e f n := by
  have h1 := trC_add h 0 1 n
  simp only [trC_zero,colC_zero] at h1
  rw [← transport_traceR (Nat.add_comm 1 n),h1,transport_add]
  exact add_comm _ _

/-- The derivative of the closed pass is the sum of all translates of the increments of the response. -/
theorem traceR_full (h : Laws H e f) (n : ℕ) : traceR H e f n = fullF (respR H e f) n := by
  induction n with
  | zero => rw [traceR_empty h,fullF_zero]
  | succ n ih =>
    rw [traceR_succ h,ih]
    exact (fullF_succ (respR H e f) n).symm

theorem trC_block (h : Laws H e f) (b w Δ : ℝ) (n : ℕ) :
    trC H e f (centreR H e f b w Δ) n = blockDifference false (diffF (respR H e f)) b w Δ n := by
  rw [trC_shift h]
  exact congrArg (fun X : Physical n => X - ((n:ℂ)*blockMean (diffF (respR H e f)) b w Δ) • 1) (traceR_full h n)

end Trace

#print axioms capsR_of_decay
#print axioms CapsR.increment
#print axioms CapsR.grow
#print axioms trC_block
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
