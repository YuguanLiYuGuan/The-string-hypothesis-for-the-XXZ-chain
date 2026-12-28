import FnCountOrder

/-! The interval estimate in the sign convention exp(uK) A exp(-uK).
The positive constant 2m+1 also works for m=0. At a physical cut
the comparison constant varies continuously in all real parameters
and is independent of the twist angle and chain lengths. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

open Gibbs.Bond
open NormedSpace
open Filter
open scoped Topology

theorem interval_expansion (m : ℕ) (f g : ℕ → ℤ)
    (hs : s = (range m).biUnion fun i => Icc (f i) (g i))
    (h : localOn a T s V) (hr : separated a T)
    {J : ℝ} (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (u : ℝ) :
    let K := ∑ i ∈ a, T i
    let d := ∑ i ∈ range m, (g i + 1 - f i).toNat
    let C := (2*m+1 : ℝ) * (2*J)
    HasSum (layer a T s V (-u)) (exp (u • K) * V * exp ((-u) • K)) ∧
    (∀ n l, countWords a T n l s V ≤ n.choose l * (2*m+1)^n * (d+l)^(n-l)) ∧
    (∀ l, ‖layer a T s V (-u) l‖ ≤
      (C*|u|)^l / l.factorial * ‖V‖ * Real.exp ((d+l : ℝ)*(C*|u|))) := by
  intro K d C
  have hd : s.card ≤ d := hs.symm ▸ (intervals m f g).1
  have hm : (outer s).card ≤ 2*m := hs.symm ▸ (intervals m f g).2
  refine ⟨?_,?_,?_⟩
  · simpa only [conjugate,neg_smul,smul_neg,neg_neg] using regroup h hr hJ ht (-u)
  · intro n l
    refine (count_le hd hm n l).trans ?_
    unfold number
    by_cases he : l ≤ n
    · have hp : (2*m)^l ≤ (2*m+1)^n :=
        (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (by omega) he)
      gcongr
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < l)]
  · intro l
    refine (norm_layer hJ ht hd hm (-u) l).trans ?_
    rw [row,abs_neg]
    have hh : 0 ≤ 2*J*|u| := by positivity
    have h1 : ((2*m:ℕ):ℝ) * (2*J*|u|) ≤ C*|u| := by
      dsimp [C]
      push_cast
      rw [mul_assoc (2*(m:ℝ)+1)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh
    have h2 : 2*J*|u| ≤ C*|u| := by
      dsimp [C]
      rw [mul_assoc (2*(m:ℝ)+1)]
      exact le_mul_of_one_le_left hh (by simp)
    gcongr

theorem cost_continuous {X : Type} [TopologicalSpace X] {b z Δ L R : X → ℝ}
    (hb : Continuous b) (hz : Continuous z) (hd : Continuous Δ)
    (hl : Continuous L) (hr : Continuous R) :
    Continuous (fun x => cost (b x) (z x) (Δ x) (L x) (R x)) := by
  unfold cost total bound Bond.size pairBound
  fun_prop

theorem relative_near {X : Type} [TopologicalSpace X] {b z Δ L R : X → ℝ}
    (hb : Continuous b) (hz : Continuous z) (hd : Continuous Δ)
    (hl : Continuous L) (hr : Continuous R) (p : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ (φ : ℝ) (periodic o : Bool) (n d : ℕ),
      Relative (half (exponent (b x) (z x) (Δ x) (L x) (R x) φ periodic (n+d)))
        (half (splitExponent o (freeExponent (b x) (z x) (Δ x) n)
          (freeExponent (b x) (z x) (Δ x) d))) C := by
  let c := fun x => Real.exp (cost (b x) (z x) (Δ x) (L x) (R x) / 2)
  have h : Continuous c := ((cost_continuous hb hz hd hl hr).div_const 2).rexp
  have hc : 0 < c p := Real.exp_pos _
  refine ⟨c p+1,by positivity,?_⟩
  have he : ∀ᶠ x in 𝓝 p, c x < c p+1 := (h.tendsto p).eventually (gt_mem_nhds (lt_add_one _))
  refine he.mono fun x hx φ periodic o n d => ?_
  obtain ⟨F,G,hf,hg,hF,hG⟩ := relative (b x) (z x) (Δ x) (L x) (R x) φ periodic o n d
  exact ⟨F,G,hf,hg,hF.trans hx.le,hG.trans hx.le⟩

#print axioms interval_expansion
#print axioms cost_continuous
#print axioms relative_near
end XXZ.AnnalsGibbs.Original.Growth
end
