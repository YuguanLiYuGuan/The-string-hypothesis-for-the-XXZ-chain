import XXZ.FcExactFiber
import XXZ.FcEtale

/-! Step 61, count §§2 and 4.2. Reuse the two filtered dimension
comparisons from FC2 with arbitrary positive weights. The assertion
here concerns the cardinality and simplicity of the general fibre. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

theorem rank_mul_weight (w v : σ → ℕ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (f : σ → A) (hd : ∀ i k, v i < k → weightedHomogeneousComponent w k (f i) = 0)
    (h0 : ∀ x : σ → ℂ, (∀ i, eval x (weightedHomogeneousComponent w (v i) (f i)) = 0) →
      x = 0) :
    genericRank (ring f) (A) * (∏ i, w i) = ∏ i, v i := by
  have hfin := finite w (fun i => (hw i).ne') v hv f hd h0
  have hi := independent f
  obtain ⟨G,hG⟩ := embed_free (ring f) (A)
  obtain ⟨H,hH⟩ := embed_finite (ring f) (A)
  obtain ⟨c,hc⟩ := upper_comparison w v hw hv f hd hi G hG
  obtain ⟨d,hd'⟩ := lower_comparison w v hw hv f hd h0 hi H hH
  exact le_antisymm
    (by simpa only [one_mul] using box_compare v w hv hw (genericRank (ring f) (A)) 1 c
          (fun m => (hc m).trans (one_mul _).symm.le))
    (by simpa only [one_mul] using box_compare w v hw hv 1 (genericRank (ring f) (A)) d
          (fun m => (one_mul _).le.trans (hd' m)))

def General (f : σ → A) (N : ℕ) : Prop :=
  ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
    Nonempty (Fin N ≃ {x : σ → ℂ // ∀ i, eval x (f i) = y i}) ∧
    ∀ x : σ → ℂ, (∀ i, eval x (f i) = y i) →
      Function.Bijective (fderiv ℂ (fun z i => eval z (f i)) x)

theorem general (f : σ → A) [Module.Finite (ring f) (A)] :
    General f (genericRank (ring f) (A)) := by
  classical
  obtain ⟨b,hb,h⟩ := generic f
  obtain ⟨c,hc,u⟩ := generic_upper f
  obtain ⟨p,hp,j⟩ := generic_fderiv f
  refine ⟨b*(c*p),mul_ne_zero hb (mul_ne_zero hc hp),fun y hy => ?_⟩
  simp only [map_mul,mul_ne_zero_iff] at hy
  obtain ⟨w,hi,hw⟩ := h y hy.1
  refine ⟨?_,fun x => j y x hy.2.2⟩
  let N := genericRank (ring f) (A)
  let e : Fin N → {x : σ → ℂ // ∀ i, eval x (f i) = y i} := fun a => ⟨w a,hw a⟩
  refine ⟨Equiv.ofBijective e ⟨fun _ _ he => hi (congrArg Subtype.val he),?_⟩⟩
  rintro ⟨x,hx⟩
  suffices x ∈ Set.range w by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,Subtype.ext ha⟩
  by_contra hn
  have he : ∀ a i, eval (Fin.cons (α := fun _ => σ → ℂ) x w a) (f i) = y i := by
    intro a
    cases a using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hw i
  exact (Nat.not_succ_le_self N) (u y hy.2.1 _
    (Fin.cons (α := fun _ => σ → ℂ) x w) (Fin.cons_injective_iff.mpr ⟨hn,hi⟩) he)

end XXZ.Step37.WeightedMap

