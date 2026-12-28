import XXZ.PhaseThreeSlater
import XXZ.PhaseThreeChosen
import XXZ.PhaseThreeBasis

/-! Step 61 rank, §3. In one diagonal block first solve for the
coefficients indexed by the input words, then separate the single-node
patterns. The nonzero normalization is common to every input column. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37 Alternant
variable {n : ℕ}

def DoubleTest (p : Pairing n) : Prop :=
  ∀ b : Fin (n/2+1), ∀ s : Sign.Pattern n (n-2*b.val),
    ∀ c : Fin b.val.centralBinom → ℝ,
    (∀ z : Fin b.val → ℝ, Function.Injective z → (∀ i, z i ∈ Chosen.unused p s) →
       ∑ v, c v * Double.alt (Double.d (Input.block_le b) v)
           (Double.points (Input.block_le b) (Sign.value (Chosen.y p) s) z) = 0) →
      ∀ v, c v = 0

theorem level_kernel (p : Pairing n) (hd : DoubleTest p)
    (b : Fin (n/2+1)) (c : Input.Block n b.val → ℝ)
    (hc : ∀ w, (doubles p w).card = b.val → ∑ j, c j * modes p w ⟨b,j⟩ = 0) :
    ∀ j, c j = 0 := by
  let y := Chosen.y p
  let a := n-2*b.val
  have h (s : Sign.Pattern n a) (v : Fin b.val.centralBinom) :
      ∑ q, c (q,v) * Sign.entry y s q = 0 := by
    refine hd b s (fun v => ∑ q, c (q,v) * Sign.entry y s q) (fun z hz hz' => ?_) v
    obtain ⟨w,hw,hw',e,he⟩ := Chosen.word (Input.block_le b) p s z hz hz'
    obtain ⟨r,hr,hR⟩ := slater_reindex (Input.block_le b) p w _ e he
    apply mul_left_cancel₀ (mul_ne_zero (factor_ne (Chosen.hy p s) (Chosen.hyp p s)) hr)
    rw [mul_zero, ← hc w hw, Fintype.sum_prod_type]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
    have hw0 : nodes p w = univ.image (Sign.value y s) := hw'
    change (_ * r) * (c (q,u) * Sign.entry y s q * _) = c (q,u) *
        ((op p q).F (nodes p w) * slaterMatrix p (Input.W n b.val (Input.block_le b) u) w)
    rw [hw0,(op p q).top _ (Chosen.hy p s),hR, Sign.entry]
    unfold y
    ring
  rintro ⟨q,v⟩
  have hi := Sign.independent (show a ≤ n by unfold a; omega) y
    (Chosen.y_ne p) (Chosen.y_sq_injective p)
  refine Fintype.linearIndependent_iff.mp hi (fun t => c (t,v)) ?_ q
  ext s
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h s v

theorem modes_kernel (p : Pairing n) (hd : DoubleTest p) (c : Input.Column n → ℝ)
    (hc : ∀ w, ∑ i, c i * modes p w i = 0) : ∀ i, c i = 0 := by
  classical
  by_contra! h
  obtain ⟨⟨b,j⟩,hj⟩ := h
  let u := univ.filter fun b : Fin (n/2+1) => ∃ j, c ⟨b,j⟩ ≠ 0
  have hu : u.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,j,hj⟩⟩
  have hmax := max'_mem u hu
  generalize hb : u.max' hu = k at *
  obtain ⟨v,hv⟩ := (mem_filter.mp hmax).2
  refine hv (level_kernel p hd k (fun i => c ⟨k,i⟩) ?_ v)
  intro w hw
  have hh := hc w
  rw [Fintype.sum_sigma,sum_eq_single_of_mem k (mem_univ _)] at hh
  · exact hh
  intro i _ hik
  refine sum_eq_zero fun j _ => ?_
  rcases hik.lt_or_gt with hl|hl
  · rw [modes_tri _ _ _ (by change i.val < _; rw [hw]; exact hl),mul_zero]
  · by_cases hz : c ⟨i,j⟩ = 0
    · rw [hz,zero_mul]
    have hi : i ∈ u := mem_filter.mpr ⟨mem_univ _,j,hz⟩
    exact (hl.not_ge ((le_max' u i hi).trans_eq hb)).elim

end XXZ.Step61.Fixed

