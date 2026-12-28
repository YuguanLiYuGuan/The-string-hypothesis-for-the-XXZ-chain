import Mathlib
import XXZ.Finite

namespace XXZ
open scoped ComplexConjugate

private def transposeBond {L M : ℕ} (j : Fin (L-1)) (s : Sector L M) : Sector L M :=
  ⟨s.val.map (bondSwap j).toEmbedding, by simp [s.property]⟩

private theorem transposeBond_twice {L M : ℕ} (j : Fin (L-1)) (s : Sector L M) :
    transposeBond j (transposeBond j s) = s := by
  apply Subtype.ext
  change (s.val.map _).map _ = s.val
  rw [Finset.map_map]
  have he : (bondSwap j).toEmbedding.trans (bondSwap j).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro x
    change (bondSwap j) ((bondSwap j) x) = x
    unfold bondSwap
    exact Equiv.swap_apply_self _ _ _
  simp [he]

private def bondPermutation {L M : ℕ} (j : Fin (L-1)) : Equiv.Perm (Sector L M) :=
  ⟨transposeBond j, transposeBond j, transposeBond_twice j, transposeBond_twice j⟩

private noncomputable def weight {L M : ℕ} (d : ℝ) (j : Fin (L-1)) (s : Sector L M) : ℝ :=
  if transposeBond j s = s then 1 - d/2 else d/2

private theorem realAction {L M : ℕ} (d : ℝ) (v : Sector L M → ℂ) (s : Sector L M) :
    openXXZ (d : ℂ) v s = ∑ j : Fin (L-1), (((weight d j s : ℝ) : ℂ)*v s - v (transposeBond j s)) := by
  apply Finset.sum_congr rfl
  intro j _
  change bondContribution _ _ ((if transposeBond j s = s then none else some (transposeBond j s)).map v) = _
  by_cases h : transposeBond j s = s
  · simp [h, weight, bondContribution]; ring
  · simp [h, weight, bondContribution]

private noncomputable def pairing {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℂ :=
  ∑ i, conj (v i) * w i

/-- For real anisotropy the spin-basis operator is Hermitian in the standard inner product. -/
theorem real_openXXZ_hermitian {L M : ℕ} (d : ℝ) (v w : Sector L M → ℂ) :
    (∑ s, conj (openXXZ (d : ℂ) v s) * w s) = ∑ s, conj (v s) * openXXZ (d : ℂ) w s := by
  simp only [realAction, map_sum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_sub, map_mul, Complex.conj_ofReal, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    ring
  · have ht := Equiv.sum_comp (bondPermutation (M := M) j) (fun s => conj (v s) * w (transposeBond j s))
    change (∑ s, conj (v (transposeBond j s)) * w (transposeBond j (transposeBond j s))) = _ at ht
    simpa only [transposeBond_twice] using ht

private theorem pairing_self_ne {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : v ≠ 0) :
    pairing v v ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hp : 0 < ∑ i, Complex.normSq (v i) :=
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simp only [pairing, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
  exact_mod_cast hp.ne'

private theorem pairing_smul_left {ι : Type*} [Fintype ι] (μ : ℂ) (v w : ι → ℂ) :
    pairing (μ • v) w = conj μ * pairing v w := by
  simp [pairing, Finset.mul_sum, mul_assoc]

private theorem pairing_smul_right {ι : Type*} [Fintype ι] (μ : ℂ) (v w : ι → ℂ) :
    pairing v (μ • w) = μ * pairing v w := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

private theorem pairing_add_left {ι : Type*} [Fintype ι] (v w u : ι → ℂ) :
    pairing (v+w) u = pairing v u + pairing w u := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

/-- No real anisotropy is a physical EP, for every open chain length and every fixed
magnetization sector. Finite-volume exclusion still allows accumulation on the real axis. -/
theorem no_real_physical_EP (L M : ℕ) (d : ℝ) : ¬ IsPhysicalEP L M (d : ℂ) := by
  rintro ⟨μ, v, w, hv, hTv, hTw⟩
  have h : ∀ a b : Sector L M → ℂ, pairing (openXXZ (d : ℂ) a) b =
      pairing a (openXXZ (d : ℂ) b) := real_openXXZ_hermitian d
  have hvv := pairing_self_ne v hv
  have he := h v v
  rw [hTv, pairing_smul_left, pairing_smul_right] at he
  have hr := mul_right_cancel₀ hvv he
  have hw := h w v
  rw [hTw, hTv, pairing_add_left, pairing_smul_left, pairing_smul_right, hr] at hw
  exact hvv (add_eq_left.mp hw)

end XXZ
