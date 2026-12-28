import AFOInsProject
import AFOInsVariance

/-! Sum the errors of the second projection, using a single cut at each
insertion, independent of the number of sites before that insertion. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}
    {n k m : ℕ} {b w Δ B K δ : ℝ}

variable [Nonempty ι]

theorem both_of_pack {X : Physical n} {Y : Physical m} {S : Product.State}
    (h : pack X = pack Y) (hx : Both S X B) : Both S Y B := by
  have he : n=m := congrArg Sigma.fst h
  subst m
  rwa [← unpack h]

theorem prefix_prepend (p : ℕ) (X : Physical n) :
    pack (join false (1:Physical (p+1)) X) = pack (join false (1:Physical p) (prependId X)) := by
  have hh : pack (prependId X) = cat (empty 1) (pack X) := by
    unfold prependId transport
    rw [pack_cast]
    rfl
  change cat (empty (p+1)) (pack X) = cat (empty p) (pack (prependId X))
  rw [hh,← cat_assoc,cat_empty]

theorem prepend_diff (z : ℂ) (X Y : Physical n) :
    prependId (X - z • Y) = prependId X - z • prependId Y := by
  have hc {a c : ℕ} (he : a=c) (U V : Physical a) :
      transport he (U - z • V) = transport he U - z • transport he V := by subst c; rfl
  unfold prependId
  rw [← hc]
  congr 1
  ext x y
  simp only [join,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def colDiff (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (n k : ℕ) (i : ι) : Physical n :=
  colR H e n i - e i • atLength (respR H e f) n k

theorem colDiff_step (hl : Laws H e f) (k t : ℕ) (i : ι) :
    colDiff H e f (k+t+1) k i = prependId (colDiff H e f (k+t) k i) +
      (headCol H e (k+t) i - e i • firstF (respR H e f) (k+t) ⟨k,by omega⟩) := by
  have h := atLength_succ (respR H e f) (k+t) ⟨k,by omega⟩
  simp only at h
  rw [colDiff, col_step hl, h, smul_add, colDiff, prepend_diff]
  abel

theorem colDiff_bound (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f) (k t : ℕ) (i : ι) (p : ℕ) :
    Both (rootAt b w Δ)
      (join false (1:Physical p) (colDiff H e f (k+t) k i))
      (Real.sqrt K * (B*k + t * (projCost ι B K * Real.exp (-δ*k)))) := by
  have hid (a : ℕ) : Both (rootAt b w Δ) (1:Physical a) 1 := Both.of_norm (by simp)
  induction t generalizing p with
  | zero =>
    simp only [Nat.add_zero,colDiff,Opp.atLength_self,smul_zero,sub_zero,Nat.cast_zero,zero_mul,add_zero]
    have hc : ‖colR H e k i‖ ≤ B*k := by simpa [colC_zero] using h.col k 0 i
    simpa only [mul_one] using (hid p).attach (Both.of_norm hc) h.kg.le h.cut
  | succ t ih =>
    have hadd (X Y : Physical (k+t+1)) :
        join false (1:Physical p) (X+Y) = join false (1:Physical p) X + join false (1:Physical p) Y := by
      ext x y
      simp only [join,Matrix.of_apply,Matrix.add_apply,mul_add]
    change Both (rootAt b w Δ) (join false (1:Physical p) (colDiff H e f (k+t+1) k i)) _
    rw [colDiff_step hl k t,hadd]
    have hprev := both_of_pack (prefix_prepend p _) (ih (p+1))
    have hnow := (hid p).attach (second_projection h hl k t i) h.kg.le h.cut
    refine (hprev.plus hnow).le (le_of_eq ?_)
    rw [Nat.cast_succ]
    ring

variable {R J T : ℝ} {d : ℂ}

def columnCost (ι : Type) [Fintype ι] (B K T : ℝ) :=
  Real.sqrt K * (B + projCost ι B K) + B*T

theorem column (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    {t : ℕ} (hk : (k:ℝ) ≤ R) (he : ((k+t:ℕ):ℝ) * Real.exp (-δ*k) ≤ R)
    (ht : Both (rootAt b w Δ) (atLength (respR H e f) (k+t) k - (((k+t:ℕ):ℂ)*d) • 1) (T*R))
    (i : ι) :
    Both (rootAt b w Δ) (colC H e d (k+t) i) (columnCost ι B K T * R) := by
  have hB := h.pos
  have hι := AxPass.card_pos (ι := ι)
  have hp : 0 ≤ projCost ι B K := by unfold projCost; positivity
  have ha := both_of_pack (nil_left _) (colDiff_bound h hl k t i 0)
  have hc : colC H e d (k+t) i = colDiff H e f (k+t) k i +
      e i • (atLength (respR H e f) (k+t) k - (((k+t:ℕ):ℂ)*d) • 1) := by
    rw [colC_shift hl,colC_zero,colDiff,smul_sub,smul_comm (e i) (_ * d)]
    abel
  rw [hc]
  refine (ha.plus (ht.scale (h.unit i))).le ?_
  have he' : (t:ℝ) * Real.exp (-δ*k) ≤ R := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left t k)) (Real.exp_pos _).le) he
  unfold columnCost
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ Real.sqrt K * B by positivity),
    mul_le_mul_of_nonneg_left he' (show 0 ≤ Real.sqrt K * projCost ι B K by positivity)]

def passCostLocal (ι : Type) [Fintype ι] (B K J T : ℝ) :=
  AxPass.card ι * (Real.sqrt K * (B*J) * B) + AxPass.card ι * (Real.sqrt K * B * (B*J)) +
    Real.sqrt K * B * columnCost ι B K T

theorem two_projections (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    {t : ℕ} (hd : 1+‖d‖ ≤ J) (hk : (k:ℝ) ≤ R)
    (he : ((k+t:ℕ):ℝ) * Real.exp (-δ*k) ≤ R)
    (ht : Both (rootAt b w Δ) (atLength (respR H e f) (k+t) k - (((k+t:ℕ):ℂ)*d) • 1) (T*R))
    (i j : ι) :
    Both (rootAt b w Δ) (derC H d (k+(k+t)) false i j) (passCostLocal ι B K J T * R) := by
  have hB := h.pos
  have hK := h.kg
  have hJ : 0 < J := (by positivity : 0 < 1+‖d‖).trans_le hd
  have hι := AxPass.card_pos (ι := ι)
  have hc := column h hl hk he ht i
  have hdk (a : ι) : Both (rootAt b w Δ) (derC H d k false a j) (B*J*R) :=
    Both.of_norm ((h.der k d a j).trans (by gcongr))
  have hdn (a : ι) : Both (rootAt b w Δ) (derC H d (k+t) false i a) (B*J*((k+t:ℕ):ℝ)) :=
    Both.of_norm ((h.der (k+t) d i a).trans (by gcongr))
  rw [cut_input (e:=e) (f:=f) hl.smooth]
  refine (((Both.sum fun a => (hdk a).attach (Both.of_norm (h.norm _ _ _)) hK.le h.cut).plus
    (Both.sum fun a => (h.res k a j).attach (hdn a) hK.le h.cut)).plus
    ((Both.of_norm (h.row k j)).attach hc hK.le h.cut)).le ?_
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ AxPass.card ι * (Real.sqrt K*B*(B*J)) by positivity)
  unfold passCostLocal
  unfold AxPass.card at hx ⊢
  linarith only [hx]

#print axioms colDiff_step
#print axioms colDiff_bound
#print axioms column
#print axioms two_projections
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

