import AFOInsColumn
import AFOInsLog

/-! The logarithmic localization estimate in the Gibbs state at the actual b,z.
The series of increments is used solely for the bulk limit of the one-point
function in Step 1. No sum over window lengths is used in Step 2. -/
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

variable [Nonempty ι] {C γ : ℝ}

def boundO (ι : Type) [Fintype ι] (B : ℝ) := AxPass.card ι * (B*B)
def bulkCost (ι : Type) [Fintype ι] (B K δ : ℝ) := seriesCost ((1+K)*incCost ι B K δ) δ

theorem bulkCost_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (hb : 0 < B) (hd : 0 < δ) (hk : 0 < K) :
    0 ≤ bulkCost ι B K δ := by
  have hι := AxPass.card_pos (ι := ι)
  have h : 0 ≤ (1+K)*incCost ι B K δ := by unfold incCost; positivity
  exact h.trans (seriesCost_ge h hd)

theorem window_data (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hq : ∀ k, Preserves (respR H e f k)) (hc : 1 ≤ C) (hg : 0 < γ)
    (hu : bulkBounds (freeExponent b w Δ) C γ) :
    let A := translates false (respR H e f)
    let u := bulkMean (freeExponent b w Δ) A
    (∀ n k, Local (freeExponent b w Δ n) k (A n k) (u k) (boundO ι B) C γ) ∧
    (∀ k, ‖u k - centreR H e f b w Δ‖ ≤ bulkCost ι B K δ * Real.exp (-δ*k)) ∧
    ‖centreR H e f b w Δ‖ ≤ boundO ι B + bulkCost ι B K δ := by
  have hB := h.pos
  have hK := h.kg
  have hδ := h.dg
  have hι := AxPass.card_pos (ι := ι)
  have hX := diffF_preserves (respR H e f) hq
  have hi : 0 ≤ incCost ι B K δ := by unfold incCost; positivity
  have h1 := fun k => (h.increment hl k).1
  have h2 := fun k => (h.increment hl k).2
  have hr := (block_local_returns hX h1 h2).translates (free_self b w Δ) hi hK h.cut false
  have hz := hr.bulk (free_self b w Δ) (zero_le_one.trans hc) hg (hu.1 _ hX)
  have hf := hu.1 _ hq
  let A := translates false (respR H e f)
  let u := bulkMean (freeExponent b w Δ) A
  have ha n k (i : Fin (n-k)) := (translates_inserted false (respR H e f) n k i).bounds
    (free_self b w Δ) hK h.cut (hq k)
  have hb (n k : ℕ) (i : Fin (n-k)) : ‖A n k i‖ ≤ boundO ι B :=
    (ha n k i).2.1.trans (h.resp k)
  have hu' (k : ℕ) : ‖u k‖ ≤ boundO ι B := by
    have hh := bulk_decay (δ:=0) (zero_le_one.trans hc) hg (free_self b w Δ) hf hb
      (fun n k i => by simp only [neg_zero,zero_mul,Real.exp_zero,mul_one]; exact (Both.of_norm (b:=b) (z:=w) (Δ:=Δ) (hb n k i)).fwd) k
    simpa using hh
  have hd := bulkCost_nonneg ι hB hδ hK
  have he (k : ℕ) : ‖u k - centreR H e f b w Δ‖ ≤ bulkCost ι B K δ * Real.exp (-δ*k) := by
    unfold u A
    rw [← bulkMean_sum_diffF hg hf k]
    refine (series_tail hδ hz (k+1)).trans (mul_le_mul_of_nonneg_left ?_ hd)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  refine ⟨fun n k => ⟨fun i => (ha n k i).1,hb n k,hu' k,hf n k⟩, he, ?_⟩
  apply (norm_le_norm_add_norm_sub' _ (u 0)).trans
  refine add_le_add (hu' 0) ?_
  rw [norm_sub_rev]
  simpa using he 0

def totalCost (ι : Type) [Fintype ι] (B K δ C γ : ℝ) :=
  let P := factor C γ δ
  let J := 1 + (boundO ι B + bulkCost ι B K δ)
  let T := normCost P (boundO ι B) (bulkCost ι B K δ)
  (|passCostLocal ι B K J T| + 2*B*J) * P

theorem unscaled (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hq : ∀ k, Preserves (respR H e f k)) (hc : 1 ≤ C) (hg : 0 < γ)
    (hu : bulkBounds (freeExponent b w Δ) C γ) (L : ℕ) (hL : 2 ≤ L) (i j : ι) :
    Both (rootAt b w Δ) (derC H (centreR H e f b w Δ) L false i j)
      (totalCost ι B K δ C γ * Real.sqrt ((L:ℝ)*Real.log L)) := by
  obtain ⟨hlocal, herr, hmean⟩ := window_data h hl hq hc hg hu
  have hb := h.pos
  have hd := h.dg
  have hι := AxPass.card_pos (ι := ι)
  let P := factor C γ δ
  let D := bulkCost ι B K δ
  let A := boundO ι B
  let J := 1 + (A + D)
  let T := normCost P A D
  let k := width δ L
  let m := radius C γ δ L
  let d := centreR H e f b w Δ
  let R := sizeR P L
  have hD : 0 ≤ D := bulkCost_nonneg ι hb hd h.kg
  have hA : 0 ≤ A := by unfold A boundO; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hj : 1 + ‖d‖ ≤ J := add_le_add_right hmean 1
  have hp : 2 ≤ P := factor_ge hc hg hd
  obtain ⟨h1,h2,_⟩ := size_bound hL hp
  have hr : 1 ≤ R := h1.trans h2
  have hr' : 0 ≤ R := zero_le_one.trans hr
  obtain ⟨hk,hm,he⟩ := windows hL hc hg hd
  have hk' : (k:ℝ) ≤ R := hk.trans h2
  let G := passCostLocal ι B K J T
  change Both _ (derC H d L false i j) ((|G| + 2*B*J) * P * _)
  rw [mul_assoc (|G| + 2*B*J)]
  change Both _ _ ((|G| + 2*B*J) * R)
  rcases le_or_gt (k+k) L with hfit | hfit
  · let t := L - (k+k)
    let n := k+t
    have heq : k+n = L := by unfold n t; omega
    have hn : n ≤ L := by omega
    have hn' : (n:ℝ) ≤ L := by exact_mod_cast hn
    have hscale : (n:ℝ) * Real.exp (-δ*k) ≤ 1 := width_scaled hL hn hd
    have hre : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1 :=
      (mul_le_mul_of_nonneg_right hn' (Gibbs.Centered.remainder_nonneg (zero_le_one.trans hc))).trans he
    have ht : Both (rootAt b w Δ) (atLength (respR H e f) n k - ((n:ℂ)*d) • 1) (T*R) := by
      have hy : (n:ℝ) * ‖bulkMean (freeExponent b w Δ) (translates false (respR H e f)) k - d‖ ≤ D := by
        refine (mul_le_mul_of_nonneg_left (herr k) (Nat.cast_nonneg n)).trans ?_
        rw [mul_left_comm]
        exact mul_le_of_le_one_right hD hscale
      exact (window_both (free_self b w Δ n) hc (hu.2 n) (hlocal n k) hre hy).le
        (cost_limit hL hp hn hk hm hA hD)
    have hu' := two_projections h hl hj hk' (hscale.trans hr) ht i j
    change Both _ (derC H d (k+n) false i j) (G*R) at hu'
    rw [heq] at hu'
    exact hu'.le (mul_le_mul_of_nonneg_right
      ((le_abs_self G).trans (le_add_of_nonneg_right (by positivity))) hr')
  · have hsmall : (L:ℝ) ≤ 2*R := by
      have hle : (L:ℝ) < (k:ℝ)+k := by exact_mod_cast hfit
      linarith
    refine Both.of_norm ((h.der L d i j).trans ?_)
    calc
      _ ≤ B*J*(2*R) := by gcongr
      _ = 2*B*J*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hr'

section Compact
variable {Ξ X : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] {β z : Ξ → ℝ}
    {F : X → Letter → ℂ → Matrix ι ι ℂ}

theorem fixed_rate (hb : Continuous β) (hz : Continuous z) (hl : ∀ s, Laws (F s) e f)
    (hq : ∀ s k, Preserves (respR (F s) e f k))
    (hc : ∀ w : Ξ, ∀ s, CapsR (F s) e f (β w) (z w) Δ B K δ) :
    ∃ C : ℝ, ∀ w : Ξ, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : ι), Both (rootAt (β w) (z w) Δ)
      ((L:ℂ)⁻¹ • derR (F s) L r i j - centreR (F s) e f (β w) (z w) Δ • passR (F s) L r 0 i j)
      (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨C,γ,hC,hg,hu⟩ := compact_link_bulk hb hz (continuous_const (y := Δ)) Clu.bergamaschiChen
  let D := totalCost ι B K δ C γ
  refine ⟨D, fun v s L hL r i j => ?_⟩
  let d := centreR (F s) e f (β v) (z v) Δ
  have hx := unscaled (hc v s) (hl s) (hq s) hC hg (hu v) L hL i j
  have h1 : Both (rootAt (β v) (z v) Δ) (derC (F s) d L r i j)
      (D * Real.sqrt ((L:ℝ)*Real.log L)) := by
    cases r
    · exact hx
    · exact reflect_both hx
  have h2 : (L:ℂ)⁻¹ • derR (F s) L r i j - d • passR (F s) L r 0 i j =
      (L:ℂ)⁻¹ • derC (F s) d L r i j := by
    have h3 : (L:ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [derC, smul_sub, smul_smul, inv_mul_cancel_left₀ h3]
  rw [h2]
  refine (h1.scale (v := (L:ℂ)⁻¹) (J := (L:ℝ)⁻¹) (by rw [norm_inv, Complex.norm_natCast])).le (le_of_eq ?_)
  rw [mul_left_comm, normalize hL]

end Compact

#print axioms window_data
#print axioms unscaled
#print axioms fixed_rate
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

