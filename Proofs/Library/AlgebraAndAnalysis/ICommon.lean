import XXZ.Paper93BHQComplete
import XXZ.Paper93BGBStation
import XXZ.FcLift

/-! Sections 3 and A.6. A multiple root of a monic target produces a
noncoprime inverse image, without a genericity condition on the target. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.Centre
open Step61.Auxiliary
variable {k : ℕ} {f : ℂ[X]}

theorem has_preimage (hf : f.IsMonicOfDegree (2*k)) :
    Nonempty (polynomialFibre k f) := by
  let y := Step61.Limit.segment k k 0 (Step61.Dimension.low k f)
  let := (center_free (le_refl k)).1
  obtain ⟨x,hx⟩ := Step37.WeightedMap.surjective (@Step61.Auxiliary.center k k) y
  exact ⟨fibreEquiv hf ⟨x,Nat.zero_le _,hx⟩⟩

theorem insert_factor (P S D : ℂ[X]) :
    centre (D*P) (D*S) = D^2 * centre P S := by
  simp only [centre,derivative_mul]
  ring

theorem drop_linear {d : ℕ} (hf : f.IsMonicOfDegree (1+d)) {z : ℂ}
    (hr : f.IsRoot z) : ∃ q : ℂ[X], q.IsMonicOfDegree d ∧ f = (X-Polynomial.C z)*q := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hr
  exact ⟨q,(isMonicOfDegree_X_sub_one z).of_mul_left (hq ▸ hf),hq⟩

theorem bad_preimage (hf : f.IsMonicOfDegree (2*(k+1))) {z : ℂ}
    (hr : f.IsRoot z) (hd : (derivative f).eval z = 0) :
    ∃ u : polynomialFibre (k+1) f, ¬ IsCoprime u.val.1 u.val.2 := by
  rw [show 2*(k+1)=1+(1+2*k) by omega] at hf
  obtain ⟨q,hq,he⟩ := drop_linear hf hr
  rw [he,derivative_mul] at hd
  have hq₀ : q.IsRoot z := by simpa [IsRoot.def] using hd
  obtain ⟨r,hr',he'⟩ := drop_linear hq hq₀
  obtain ⟨⟨⟨P,S⟩,hp,hs,hv⟩⟩ := has_preimage hr'
  change P.IsMonicOfDegree k at hp
  change S.degree < ↑k at hs
  change centre P S = r at hv
  have hu : ((X-Polynomial.C z)*P).IsMonicOfDegree (k+1) := by
    rw [Nat.add_comm]
    exact (isMonicOfDegree_X_sub_one z).mul hp
  have hw : ((X-Polynomial.C z)*S).degree < ↑(k+1) := by
    by_cases h : S = 0
    · simp [h]
    have h' := (natDegree_lt_iff_degree_lt h).mpr hs
    have ht : ((X-Polynomial.C z)*S).natDegree ≤ (X-Polynomial.C z).natDegree + S.natDegree := natDegree_mul_le
    rw [natDegree_X_sub_C] at ht
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show ((X-Polynomial.C z)*S).natDegree < k+1 by omega))
  have hh : centre ((X-Polynomial.C z)*P) ((X-Polynomial.C z)*S) = f := by
    rw [insert_factor,hv,he,he',sq,mul_assoc]
  refine ⟨⟨((X-Polynomial.C z)*P,(X-Polynomial.C z)*S),hu,hw,hh⟩,fun hc => ?_⟩
  exact not_isUnit_X_sub_C z (hc.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _))

theorem roots_simple (hf : f.IsMonicOfDegree (2*k))
    (hc : ∀ u : polynomialFibre k f, IsCoprime u.val.1 u.val.2)
    (z : ℂ) (hr : f.IsRoot z) : (derivative f).eval z ≠ 0 := by
  cases k with
  | zero =>
    have : f = 1 := isMonicOfDegree_zero_iff.mp hf
    simp [this,IsRoot.def] at hr
  | succ k =>
    intro hd
    obtain ⟨u,hu⟩ := bad_preimage hf hr hd
    exact hu (hc u)

end XXZ.Paper93B.Centre
