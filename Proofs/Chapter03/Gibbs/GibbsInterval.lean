import AnnalsGibbs.GibbsCovariance

/-! Lemma 3.1 on any subinterval. The outside identity operators cost
two applications of the cut estimate for squared norms. Compactness
is used jointly in the spectral parameter and the free-end state. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

open Step61.Site.Fusion.Spin.MetricForm.Line
open Inversion.Reorder

def insertAt (r : Bool) (l k : ℕ) (A : Physical d) : Physical (l+d+k) :=
  join r (join r (1 : Physical l) A) (1 : Physical k)

theorem subinterval {S : Product.State} {C : ℝ} (hc : 0 < C) (hcut : Cut S C)
    (hs : ∀ n, (S n * (S n)ᴴ).trace.re = 1)
    (r : Bool) (l k : ℕ) (A : Physical d) :
    freeNorm S (insertAt r l k A) ≤ C * freeNorm S A := by
  have he (n : ℕ) : weighted (S n) 1 = 1 := by
    rw [weighted, Matrix.one_mul, square_trace, hs]
  have ht := hcut r l d 1 A
  rw [he, mul_one] at ht
  have hu := hcut r (l+d) k (join r (1 : Physical l) A) 1
  rw [he, mul_one] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left ht hc.le)
  rw [← mul_assoc, ← sq] at hh
  have hsq := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le] at hsq
  exact hsq

variable {M : ℕ} {b : Bool} {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {a x y : T → ℝ} {C : ℝ}

theorem compact_interval {ρ : Z → Product.State}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (a t) (y t)) (hne : ∀ t, x t ≠ 0)
    (hρ : Free ρ C) (hs : ∀ z n, (ρ z n * (ρ z n)ᴴ).trace.re = 1) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (r o : Bool) (i j : Index M),
      let A := entry M (anisotropy (a t)) (point (M+1) b (a t) (x t) (y t)) (order o d) i j
      freeNorm (ρ z) (insertAt r l k A) + freeNorm (ρ z) (insertAt r l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  let η := fun t : T × Z => anisotropy (a t.1)
  let v := fun t : T × Z => point (M+1) b (a t.1) (x t.1) (y t.1)
  have hη : Continuous η := by unfold η anisotropy; fun_prop
  have hv : Continuous v := by unfold v point anisotropy; fun_prop
  let P := fun (t : T × Z) (B γ : ℝ) => ∀ d o (i j : Index M),
    let A := entry M (η t) (v t) (order o d) i j
    freeNorm (ρ t.2) A + freeNorm (ρ t.2) Aᴴ ≤ B * Real.exp (-γ*d)
  obtain ⟨H,_,hH⟩ := operator_compact ha hx hy h hne
  have hm : ∀ t {B γ B' γ'}, 0 < B → B ≤ B' → γ' ≤ γ → P t B γ → P t B' γ' := by
    intro t B γ B' γ' hB hB' hγ ht d o i j
    exact (ht d o i j).trans (mul_le_mul hB' (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (hB.le.trans hB'))
  have hu : ∀ s, ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ := by
    intro s
    obtain ⟨R,e,hR,hf,he,hn⟩ := hρ.refresh s.2
    exact local_free_decay_of_U (s:=s) (ρ:=fun z => ρ z.2) (η:=η) (v:=v) (H:=H)
      (h s.1) (hne s.1) rfl rfl hη.continuousAt hv.continuousAt
      (fun n => ((hρ.continuous n).comp continuous_snd).continuousAt) hρ.pos
      (fun z => hρ.cut z.2) hR hf he hn (fun r n i j c d =>
        (le_add_of_nonneg_right (norm_nonneg _)).trans
          (hH s.1 n (order r n) i j c d (0,0) (0,0)))
  obtain ⟨B,γ,hB,hγ,hP⟩ := compact_constants hm hu
  refine ⟨C*B,γ,mul_pos hρ.pos hB,hγ,?_⟩
  intro t z l d k r o i j
  dsimp only
  have hi := subinterval hρ.pos (hρ.cut z) (hs z) r l k (d:=d)
  have hadj (A : Physical d) : (insertAt r l k A)ᴴ = insertAt r l k Aᴴ := by
    simp only [insertAt, join_adjoint, conjTranspose_one]
  rw [hadj, mul_assoc]
  refine (add_le_add (hi _) (hi _)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hP (t,z) d o i j) hρ.pos.le

theorem compact_interval_gibbs {H : Z → Product.State}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (a t) (y t)) (hne : ∀ t, x t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n)) (hC : 0 < C)
    (hcut : ∀ s o n k,
      ‖join o (half (-H s n)) (half (-H s k)) * half (H s (n+k))‖ ≤ C ∧
      ‖half (-H s (n+k)) * join o (half (H s n)) (half (H s k))‖ ≤ C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (r o : Bool) (i j : Index M),
      let A := entry M (anisotropy (a t)) (point (M+1) b (a t) (x t) (y t)) (order o d) i j
      freeNorm (root (H z)) (insertAt r l k A) + freeNorm (root (H z)) (insertAt r l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  have hρ := free hc hh hC (fun s o n k => relative_cut o _ _ _
    (hcut s o n k).1 (hcut s o n k).2) (fun s o k hk =>
      refresh_limit (hh s) (variance_limit (ht s o k hk)))
  refine compact_interval ha hx hy h hne hρ ?_
  intro z n
  rw [root_eq _ (hh _ _), state_trace (hh _ _)]

#print axioms compact_interval_gibbs
#print axioms subinterval
#print axioms compact_interval
end XXZ.AnnalsGibbs.Gibbs
end
