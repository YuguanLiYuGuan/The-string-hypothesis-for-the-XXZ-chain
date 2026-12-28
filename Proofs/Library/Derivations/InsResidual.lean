import AFOInsInterior

/-! The actual retained part after both projections, before taking its
variance. All costs are for the unnormalised derivative. -/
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

variable [Nonempty ι] {t : ℕ} {C γ : ℝ}

def kept (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (n k m : ℕ) : Physical n :=
  ∑ x, retain m (translates false (respR H e f) n k) x

theorem kept_column (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hq : ∀ k, Preserves (respR H e f k)) (k t m : ℕ) (i : ι) :
    Both (rootAt b w Δ)
      (colR H e (k+t) i - e i • kept H e f (k+t) k m)
      (Real.sqrt K * (B*k + t * (projCost ι B K * Real.exp (-δ*k))) +
       B * (2*m*boundO ι B)) := by
  let X := translates false (respR H e f) (k+t) k
  have hb := h.pos
  have hi := AxPass.card_pos (ι:=ι)
  have ha (x : Fin (k+t-k)) : ‖X x‖ ≤ boundO ι B := by
    have hh := (translates_inserted false (respR H e f) (k+t) k x).bounds
      (free_self b w Δ) h.kg h.cut (hq k)
    exact hh.2.1.trans (h.resp k)
  have hx := omit_ends m X (show 0 ≤ boundO ι B by unfold boundO; positivity) ha
  have hc := both_of_pack (nil_left _) (colDiff_bound h hl k t i 0)
  have hz := hc.plus ((Both.of_norm hx).scale (h.unit i))
  rw [show atLength (respR H e f) (k+t) k = ∑ x, X x from rfl] at hz
  rw [smul_sub,sub_add_sub_cancel] at hz
  exact hz

def residualCost (ι : Type) [Fintype ι] (B K δ : ℝ) (k t m : ℕ) :=
  AxPass.card ι * (Real.sqrt K * (B*k) * B) +
  AxPass.card ι * (Real.sqrt K * (B * Real.exp (-δ*k)) * (B*((k+t:ℕ):ℝ))) +
  Real.sqrt K * B * (Real.sqrt K * (B*k + t * (projCost ι B K * Real.exp (-δ*k))) +
    B * (2*m*boundO ι B))

/-- The retained part is precisely the initial rank-one factor times
the sum of translates, with m extra positions omitted on each side. -/
theorem localized (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hq : ∀ k, Preserves (respR H e f k)) (k t m : ℕ) (i j : ι) :
    Both (rootAt b w Δ)
      (derR H (k+(k+t)) false i j - join false (rowR H f k j) (e i • kept H e f (k+t) k m))
      (residualCost ι B K δ k t m) := by
  have hd (a : ℕ) (x y : ι) : Both (rootAt b w Δ) (derC H 0 a false x y) (B*a) :=
    Both.of_norm (by simpa using h.der a 0 x y)
  have hs (U V : Physical (k+t)) :
      join false (rowR H f k j) U - join false (rowR H f k j) V =
        join false (rowR H f k j) (U - V) := by
    ext x y
    simp only [join,Matrix.of_apply,Matrix.sub_apply,mul_sub]
  rw [← derC_zero,cut_input (e:=e) (f:=f) hl.smooth,colC_zero,add_sub_assoc,hs]
  have hk := h.kg.le
  exact ((Both.sum fun a => (hd k a j).attach (Both.of_norm (h.norm _ _ _)) hk h.cut).plus
    (Both.sum fun a => (h.res k a j).attach (hd (k+t) i a) hk h.cut)).plus
    ((Both.of_norm (h.row k j)).attach (kept_column h hl hq k t m i) hk h.cut)

def residualFactor (ι : Type) [Fintype ι] (B K δ C γ : ℝ) :=
  let P := factor C γ δ * (δ/2)
  2 * (AxPass.card ι * (Real.sqrt K * B * B)) +
  Real.sqrt K * B * (Real.sqrt K * (B + projCost ι B K) + B * (2*P*boundO ι B))

theorem residual_bound (hB : 0 < B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    {L : ℕ} (hL : 2 ≤ L) (hk : k = width δ L) (ht : k+(k+t) = L) :
    residualCost ι B K δ k t (radius C γ δ L) ≤ residualFactor ι B K δ C γ * k := by
  have hι := AxPass.card_pos (ι:=ι)
  have hO : 0 ≤ boundO ι B := by unfold boundO; positivity
  have hP : 0 ≤ projCost ι B K := by unfold projCost; positivity
  have h1 : (1:ℝ) ≤ k := by
    have hl : 0 < Real.log L := by linarith [log_lower hL]
    have h0 : 0 < k := by rw [hk,width]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast (show 1 ≤ k by omega)
  have hm : (radius C γ δ L:ℝ) ≤ factor C γ δ * (δ/2) * k := by
    rw [hk]
    exact radius_multiple hL hc hg hd
  have hu {a : ℕ} (ha : a ≤ L) : (a:ℝ)*Real.exp (-δ*k) ≤ k := by
    rw [hk] at h1 ⊢
    exact (width_scaled hL ha hd).trans h1
  have h2 := hu (show k+t ≤ L by omega)
  have h3 := hu (show t ≤ L by omega)
  unfold residualCost residualFactor
  dsimp only
  linarith only [
    mul_le_mul_of_nonneg_left hm (show 0 ≤ Real.sqrt K*B*B*2*boundO ι B by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ AxPass.card ι*Real.sqrt K*B*B by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.sqrt K*B*Real.sqrt K*projCost ι B K by positivity)]

#print axioms kept_column
#print axioms localized
#print axioms residual_bound
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

