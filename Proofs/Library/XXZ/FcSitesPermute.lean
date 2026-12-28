import XXZ.FcPermuteCycle
import XXZ.FcSiteInterpolation
import Mathlib.GroupTheory.Perm.Sign

/-! Signed permutations preserve the sector spectrum locally at the
homogeneous sites. The bound is on all sites, independently of their order. -/
noncomputable section
open Complex Filter Matrix Equiv
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Bethe

variable {L M : ℕ} {η : ℂ}

def SmallSites (r : ℝ) (d : Fin L → ℂ) : Prop := ∀ i, ‖d i‖ < r

def SwapRadius (L M : ℕ) (η : ℂ) (r : ℝ) : Prop :=
  ∀ (i j : Fin L) (z : ℂ), ‖z‖ < 2*r → IsUnit (checkedR M i j η z)

theorem exists_swapRadius (L M : ℕ) (he : sinh η ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ SwapRadius L M η r := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i j : Fin L, IsUnit (checkedR M i j η z) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht : ContinuousAt (checkedR M i j η) 0 :=
      (checkedR_analyticAt M i j he (v:=id) analyticAt_id rfl).continuousAt
    have hn : (checkedR M i j η 0).det ≠ 0 := by rw [checkedR_zero _ _ _ he,det_one];exact one_ne_zero
    filter_upwards [((continuous_id.matrix_det : Continuous (det : Matrix (Sector L M) (Sector L M) ℂ → ℂ)).continuousAt.comp ht).eventually_ne hn] with z hz
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,by positivity,fun i j z hz => hb ?_ i j⟩
  rw [Metric.mem_ball,dist_zero_right]
  linarith

variable {r : ℝ}

theorem spectrum_permute_sites (he : sinh η ≠ 0) (hr : SwapRadius L M η r)
    (u : ℂ) (p : Equiv.Perm (Fin L)) (d : Fin L → ℂ) (hd : SmallSites r d) :
    spectrum ℂ (inhomogeneousSectorTransfer L M η (d ∘ p) u) =
      spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
  cases L with
  | zero =>
    have eq : d ∘ p = d := funext (fun j => Fin.elim0 j)
    rw [eq]
  | succ n =>
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hp using Submonoid.closure_induction generalizing d with
    | one => rfl
    | mul a b _ _ ha hb => exact (hb _ (fun i => hd (a i))).trans (ha d hd)
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      have e := inhomogeneousSectorTransfer_adjacent M (j:=i.castSucc) (k:=i.succ) rfl he d u
      obtain ⟨v,hv⟩ := hr i.castSucc i.succ (d i.succ - d i.castSucc)
        ((norm_sub_le ..).trans_lt (by linarith [hd i.succ,hd i.castSucc]))
      rw [← hv] at e
      have eq := congrArg (fun X => X * (↑v⁻¹ : Matrix _ _ ℂ)) e
      simp only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at eq
      rw [eq, ← Matrix.mul_assoc]
      exact spectrum.units_conjugate

theorem spectrum_one_sign (he : sinh η ≠ 0) (hr : SwapRadius L M η r) (u : ℂ)
    (d : Fin L → ℂ) (hd : SmallSites r d) (j : Fin L) :
    spectrum ℂ (inhomogeneousSectorTransfer L M η (Function.update d j (-d j)) u) =
    spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ n =>
    let p := Equiv.swap (Fin.last n) j
    let e := Function.update d j (-d j)
    have he' : SmallSites r e := by
      intro i
      by_cases hij : i = j
      · simpa [e,hij] using hd j
      simpa [e,Function.update_of_ne hij] using hd i
    have hp : p (Fin.last n) = j := Equiv.swap_apply_left _ _
    have hh : e ∘ p = Function.update (d ∘ p) (Fin.last n) (-(d ∘ p) (Fin.last n)) := by
      funext i
      by_cases hi : i = Fin.last n
      · simp [e,hi,hp]
      have h' : p i ≠ j := by rw [← hp]; exact p.injective.ne hi
      simp [Function.update_of_ne hi,e,Function.update_of_ne h']
    rw [← spectrum_permute_sites he hr u p e he', hh,
      inhomogeneousSectorTransfer_last_sign M _ rfl, spectrum_permute_sites he hr u p d hd]

theorem spectrum_sites_sign (he : sinh η ≠ 0) (hr : SwapRadius L M η r)
    (u : ℂ) (d e : Fin L → ℂ) (hd : SmallSites r d)
    (hs : ∀ i, e i = d i ∨ e i = -d i) :
    spectrum ℂ (inhomogeneousSectorTransfer L M η e u) =
    spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
  classical
  let d' (s : Finset (Fin L)) := fun i => if i ∈ s then e i else d i
  have eq (s : Finset (Fin L)) : spectrum ℂ (inhomogeneousSectorTransfer L M η (d' s) u) =
      spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
    induction s using Finset.induction_on with
    | empty => simp [d']
    | @insert j s hn ih =>
      have hds : SmallSites r (d' s) := by
        intro i
        rcases hs i with hi | hi <;> by_cases hm : i ∈ s <;>
          simpa [d',hm,hi] using hd i
      rw [← ih]
      rcases hs j with hj | hj
      · have h : d' (insert j s) = d' s := by
          funext i; by_cases hi : i = j <;> simp [d',hi,hj]
        rw [h]
      have h : d' (insert j s) = Function.update (d' s) j (-d' s j) := by
        funext i
        by_cases hi : i = j
        · simp [d',hi,hj,hn]
        simp [d',hi]
      rw [h]
      exact spectrum_one_sign he hr u (d' s) hds j
  simpa [d'] using eq Finset.univ

end XXZ.Bethe
