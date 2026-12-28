import XXZ.PhaseThreePrimitiveSignLimit
import XXZ.PhaseThreeAnchorActual

/-! Step 26 §3. Extract a common subsequence for all endpoint signs,
including the global sign. Separation is needed only between columns
whose occupied positions and shape are identical. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

def endScaled (m : Shape (2*n)) (j : J) (x : Line n) :=
  x.q ^ (-((H m j/2:ℕ):ℤ)) * endValue j x

theorem global_sq (x : Line n) : globalValue x ^ 2 = ((4:ℂ)^n)^2 := by
  have h : x.baxter (-x.q)^2 = (4*x.q)^(2*n) :=
    FcWronskian.A_homogeneous_sq n x.w x.η x.site_eq
  rw [globalValue,mul_pow,h,mul_pow,show 2*n=n*2 by omega,pow_mul (4:ℂ),pow_mul x.q,
    inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ x.q_ne)),mul_one]

private theorem sq_bound {x : ℕ → ℂ} {c : ℂ}
    (h : Tendsto (fun i => x i ^ 2) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖x i‖ ≤ C := by
  refine ⟨‖c‖+2,?_⟩
  filter_upwards [h.norm.eventually (ge_mem_nhds (lt_add_one _))] with i hi
  rw [norm_pow] at hi
  nlinarith [sq_nonneg (‖x i‖-1)]

theorem endpoint_selection (m : I → Shape (2*n)) (p : ℕ → Frame n)
    (hb : ∀ a j, evenRow j = true → ∃ C : ℝ, ∀ᶠ i in atTop,
      ‖endScaled (m a) j ((p i).line a)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (root : I → J → ℂ) (bit : I → ℂ), StrictMono φ ∧
      (∀ a j, evenRow j = true →
        Tendsto (fun i => endScaled (m a) j ((p (φ i)).line a)) atTop (𝓝 (root a j))) ∧
      (∀ a, Tendsto (fun i => globalValue ((p (φ i)).line a)) atTop (𝓝 (bit a))) ∧
      ∀ a, bit a ^ 2 = ((4:ℂ)^n)^2 := by
  let x (i : ℕ) (r : I × Option J) : ℂ :=
    match r.2 with
    | none => globalValue ((p i).line r.1)
    | some j => if evenRow j then endScaled (m r.1) j ((p i).line r.1) else 0
  have hx : ∀ r, ∃ C : ℝ, ∀ᶠ i in atTop, ‖x i r‖ ≤ C := by
    rintro ⟨a,_|j⟩
    · apply sq_bound (c := ((4:ℂ)^n)^2)
      simp only [x,global_sq]
      exact tendsto_const_nhds
    · by_cases he : evenRow j = true
      · simpa only [x,he,↓reduceIte] using hb a j he
      · exact ⟨0,by simp [x,he]⟩
  obtain ⟨φ,v,hφ,hv⟩ := Fused.subseq_finite x hx
  refine ⟨φ,fun a j => v (a,some j),fun a => v (a,none),hφ,?_,fun a => hv (a,none),?_⟩
  · intro a j hj
    simpa only [x,hj,↓reduceIte] using hv (a,some j)
  · intro a
    have h := (hv (a,none)).pow 2
    simp only [x,global_sq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

theorem endpoint_separate {m : I → Shape (2*n)} {O : I → J → Multiset ℂ} {p : ℕ → Frame n}
    {φ : ℕ → ℕ} {root : I → J → ℂ} {bit : I → ℂ} (hφ : StrictMono φ)
    (heven : ∀ a j, -1 ∈ O a j → evenRow j = true)
    (hr : ∀ a j, evenRow j = true →
      Tendsto (fun i => endScaled (m a) j ((p (φ i)).line a)) atTop (𝓝 (root a j)))
    (hg : ∀ a, Tendsto (fun i => globalValue ((p (φ i)).line a)) atTop (𝓝 (bit a)))
    (sep : ∀ a b, a ≠ b → m a = m b → O a = O b → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ i in atTop, ε ≤ ‖globalValue ((p i).line a) - globalValue ((p i).line b)‖ ∨
        ∃ j, -1 ∈ O a j ∧ ε ≤ ‖endScaled (m a) j ((p i).line a) -
          endScaled (m b) j ((p i).line b)‖) :
    ∀ a b, m a = m b → O a = O b → (∀ j, -1 ∈ O a j → root a j = root b j) →
      bit a = bit b → a = b := by
  intro a b hm ho hv he
  by_contra hne
  obtain ⟨ε,hε,ht⟩ := sep a b hne hm ho
  have h := ((hg a).sub (hg b)).norm
  rw [he,sub_self,norm_zero] at h
  have hj : ∀ᶠ i in atTop, ∀ j, -1 ∈ O a j →
      ‖endScaled (m a) j ((p (φ i)).line a) - endScaled (m b) j ((p (φ i)).line b)‖ < ε := by
    apply eventually_all.mpr
    intro j
    by_cases hj : -1 ∈ O a j
    · have hz := ((hr a j (heven a j hj)).sub (hr b j (heven a j hj))).norm
      rw [hv j hj,sub_self,norm_zero] at hz
      exact (hz.eventually (gt_mem_nhds hε)).mono fun i hi _ => hi
    exact Eventually.of_forall fun _ ha => False.elim (hj ha)
  obtain ⟨i,hi,hi',hi''⟩ := ((hφ.tendsto_atTop.eventually ht).and
    ((h.eventually (gt_mem_nhds hε)).and hj)).exists
  rcases hi with g | ⟨j,hj',g⟩
  · exact (not_lt.mpr g) hi'
  · exact (not_lt.mpr g) (hi'' j hj')

theorem endScaled_bound {m : Shape (2*n)} {j : J} {top : ℕ} {p : ℕ → Line n}
    {B : ℂ[X]} (ht : mass m = 2*n) (he : evenRow j = true) (hp : 2 ∣ H m j)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hn : top < j.val+1 → H m j = 0)
    (low : j.val+1 ≤ top → ∃ S : Set ℂ, S.Infinite ∧ ∀ z ∈ S,
      Tendsto (fun i => (p i).q ^ (-(H m j:ℤ)) * Fused.value (p i) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H m j)*B.eval z)))
    (high : top < j.val+1 → ∃ S : Set ℂ, S.Infinite ∧
      ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖Fused.value (p i) (j.val+1) z‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖endScaled m j (p i)‖ ≤ C := by
  have hj : Even (j.val+1) := Nat.even_iff.mpr (of_decide_eq_true he)
  rcases le_or_gt (j.val+1) top with h|h
  · obtain ⟨S,hS,hv⟩ := low h
    exact sq_bound (Fused.signed_sq hq hj (size_le ht j).2 hp hS hv)
  · obtain ⟨S,hS,hv⟩ := high h
    simpa [endScaled,hn h,endValue] using Fused.signed_bounded hq hj hS hv

end XXZ.Step61.Fixed.Anchor
