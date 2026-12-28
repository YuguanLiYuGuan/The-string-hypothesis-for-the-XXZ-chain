import XXZ.PhaseThreeBaxter
import XXZ.FcSitesShifts

/-! Step 60 finitebranch §1. For the homogeneous site polynomial,
two adjacent roots force a zero of sinh at their midpoint. Even if the
two arguments coincide, 1+y cancels the only problematic term. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {η : ℂ}

theorem two_shifts (u η : ℂ) :
    s (u+η/2) - s (u-η/2) = 2*sinh u*cosh u*sinh η := by
  have h : sinh η = 2*sinh (η/2)*cosh (η/2) :=
    (congrArg sinh (show η=2*(η/2) by ring)).trans (sinh_two_mul _)
  rw [s,s,sinh_add,sinh_sub,h]
  ring

theorem cosh_shift (u : ℂ) : 1+s u = cosh u ^ 2 := by
  unfold s
  linear_combination -(cosh_sq_sub_sinh_sq u)

theorem one_of_two (hn : sinh η ≠ 0) (v : ℂ) :
    sinh (v+η/2) ≠ 0 ∨ sinh (v-η/2) ≠ 0 := by
  by_contra! h
  apply hn
  calc
    _ = sinh ((v+η/2)-(v-η/2)) := by congr 1;ring
    _ = 0 := by rw [sinh_sub,h.1,h.2];ring

theorem adjacent {n : ℕ} (hn : sinh η ≠ 0) (x : Index n → ℂ)
    (hx : site n (cosh η) x = X^(2*n)) (u : ℂ)
    (ha : (Q n x).eval (s (u+η/2)) = 0)
    (hb : (Q n x).eval (s (u-η/2)) = 0) : sinh u = 0 := by
  by_contra hu
  have hh : (site n (cosh η) x).eval (s u) = 0 := by
    by_cases h : s (u+η/2) = s (u-η/2)
    · have he := (two_shifts u η).symm.trans (sub_eq_zero.mpr h)
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).resolve_left
        (mul_ne_zero two_ne_zero hu)
      unfold site
      rw [eval_add,eval_mul,eval_add,eval_one,eval_X,cosh_shift,hz,zero_pow (by decide : 2≠0),
        zero_mul,add_zero,product_spec (argSum_eval u η) (argProd_eval u η)]
      exact mul_eq_zero_of_left ha _
    rw [site_eval_rapidity _ _ u η h,ha,hb]
    simp
  rw [hx,eval_pow,eval_X] at hh
  exact pow_ne_zero _ (pow_ne_zero _ hu) hh

def EqualShifts (q r : ℂ[X]) (η : ℂ) : Prop :=
  ∀ u, q.eval (s (u+η/2)) * r.eval (s (u-η/2)) =
    q.eval (s (u-η/2)) * r.eval (s (u+η/2))

theorem EqualShifts.cancel {q r f : ℂ[X]} (he : EqualShifts (f*q) (f*r) η) (hf : f ≠ 0) :
    EqualShifts q r η := by
  intro u
  have h (P R : ℂ[X]) :
      ContinuousAt (fun v => P.eval (s (v+η/2)) * R.eval (s (v-η/2))) u := by
    unfold s; fun_prop
  have h' : ContinuousAt (fun v => q.eval (s (v-η/2)) * r.eval (s (v+η/2))) u := by
    unfold s; fun_prop
  refine tendsto_nhds_unique_of_frequently_eq (h q r).tendsto h'.tendsto ?_
  have hd := (dense_eval η f hf).inter_of_isOpen_right (dense_eval (-η) f hf) (open_eval (-η) f)
  apply (mem_closure_iff_frequently.mp (hd u)).mono
  rintro v ⟨h₁,h₂⟩
  change f.eval (s (v+(-η)/2)) ≠ 0 at h₂
  rw [neg_div,← sub_eq_add_neg] at h₂
  apply mul_left_cancel₀ (mul_ne_zero (show f.eval (s (v+η/2)) ≠ 0 from h₁) h₂)
  have hv := he v
  simp only [eval_mul] at hv
  linear_combination hv


theorem no_lower_shift {n : ℕ} (hn : sinh η ≠ 0) (x : Index n → ℂ)
    (hx : site n (cosh η) x = X^(2*n))
    {r : ℂ[X]} (hr : r ≠ 0) (hdeg : r.natDegree < n)
    (he : EqualShifts (Q n x) r η) : False := by
  obtain ⟨hm,hd⟩ := Q_leading n x
  obtain ⟨q,t,f,hc,hq,ht⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hm.ne_zero r
  have hf := left_ne_zero_of_mul (ht.trans_ne hr)
  have hq' := right_ne_zero_of_mul (hq.trans_ne hm.ne_zero)
  have ht' := right_ne_zero_of_mul (ht.trans_ne hr)
  have he' : EqualShifts q t η :=
    EqualShifts.cancel (by rw [hq,ht];exact he) hf
  have hdq : 0 < q.natDegree := by
    rw [← hq,natDegree_mul hf hq'] at hd
    rw [← ht,natDegree_mul hf ht'] at hdeg
    omega
  have hqn : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hq']
    exact_mod_cast hdq.ne'
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root q hqn
  have hty : t.eval y ≠ 0 := by
    intro h
    obtain ⟨a,b,hab⟩ := hc.isCoprime
    have eq := congrArg (eval y) hab
    rw [eval_add,eval_mul,eval_mul,eval_one,hy.eq_zero,h] at eq
    simp at eq
  let v := fcShift y
  have hv : s v = y := fcShift_spec y
  have bad (u : ℂ) (e : s (u+η/2) = y ∨ s (u-η/2) = y) : sinh u = 0 := by
    have hv' := he' u
    have pair : q.eval (s (u+η/2)) = 0 ∧ q.eval (s (u-η/2)) = 0 := by
      rcases e with e|e
      · rw [e,hy.eq_zero,zero_mul] at hv'
        exact ⟨e.symm ▸ hy.eq_zero, (mul_eq_zero.mp hv'.symm).resolve_right hty⟩
      · rw [e,hy.eq_zero,zero_mul] at hv'
        exact ⟨(mul_eq_zero.mp hv').resolve_right hty,e.symm ▸ hy.eq_zero⟩
    apply adjacent hn x hx u
    · rw [← hq,eval_mul,pair.1,mul_zero]
    · rw [← hq,eval_mul,pair.2,mul_zero]
  rcases one_of_two hn v with h|h
  · exact h (bad _ (Or.inr (by rw [add_sub_cancel_right,hv])))
  · exact h (bad _ (Or.inl (by rw [sub_add_cancel,hv])))

end XXZ.Step60.Fusion

