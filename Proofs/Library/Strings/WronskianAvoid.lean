import StringsIX.WronskianReflection

/-! Products over a full period, with an explicit nonzero test in the
polynomial span. The proof does not choose any of the Bethe roots. -/
noncomputable section
namespace XXZ.StringsIX.Wronskian
open Polynomial Complex Finset
variable {n m : ℕ} {f g : ℂ → ℂ} {η : ℂ}
set_option maxHeartbeats 1150000

theorem joint (hf : Span n f) (hg : Span m g) (he : Hit f) (hd : Hit g) :
    Hit (fun x => f x * g x) := by
  obtain ⟨p,-,hp⟩ := hf
  obtain ⟨q,-,hq⟩ := hg
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := hd
  have hpn : p ≠ 0 := by
    intro e
    have h := hp u
    rw [e,eval_zero] at h
    exact mul_ne_zero (pow_ne_zero n (exp_ne_zero _)) hu h.symm
  have hqn : q ≠ 0 := by
    intro e
    have h := hq v
    rw [e,eval_zero] at h
    exact mul_ne_zero (pow_ne_zero m (exp_ne_zero _)) hv h.symm
  by_contra h
  apply mul_ne_zero hpn hqn
  let _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono ?_
  intro x hx
  change _ = _
  obtain ⟨w,rfl⟩ := cover (show x ≠ 0 from hx.2)
  have hw : f w * g w = 0 := by by_contra k; exact h ⟨w,k⟩
  rw [eval_zero,eval_mul,hp,hq,mul_mul_mul_comm,hw,mul_zero]

def orbit (f : ℂ → ℂ) (η : ℂ) (s : ℕ) (u : ℂ) :=
  ∏ i ∈ range s, f (u+i*η)

theorem Span.orbit (hf : Span n f) (η : ℂ) (s : ℕ) :
    Span (s*n) (orbit f η s) := by
  induction s with
  | zero => unfold Wronskian.orbit; simpa using Span.const 1
  | succ s ih =>
    unfold Wronskian.orbit
    simpa only [Wronskian.orbit,prod_range_succ,Nat.succ_mul] using
      ih.mul (hf.shift (s*η))

theorem Hit.orbit (he : Hit f) (hf : Span n f) (η : ℂ) (s : ℕ) :
    Hit (orbit f η s) := by
  induction s with
  | zero => exact ⟨0,by simp [Wronskian.orbit]⟩
  | succ s ih =>
    have hk : Hit (fun u => f (u+s*η)) := by
      obtain ⟨u,hu⟩ := he
      exact ⟨u-s*η,by simpa only [sub_add_cancel] using hu⟩
    unfold Wronskian.orbit
    simpa only [Wronskian.orbit,prod_range_succ] using
      joint (hf.orbit η s) (hf.shift (s*η)) ih hk

theorem Span.sign (hf : Span n f) {v : ℂ} (hv : exp v ^ 2 = 1) (u : ℂ) :
    f (u+v) = exp v ^ n * f u := by
  obtain ⟨p,-,hp⟩ := hf
  have h := hp (u+v)
  rw [mul_add,exp_add _ (2*v),two_mul v,exp_add v,← sq,hv,mul_one,hp,
    exp_add,mul_pow,mul_assoc] at h
  have k := mul_left_cancel₀ (pow_ne_zero n (exp_ne_zero u)) h
  calc
    _ = (exp v ^ 2)^n * f (u+v) := by rw [hv,one_pow,one_mul]
    _ = _ := by rw [← pow_mul,mul_comm 2 n,pow_mul,sq,mul_assoc,← k]

theorem orbit_step (hf : Span n f) {s : ℕ} (hv : exp (s*η)^2 = 1) (u : ℂ) :
    orbit (fun x => f (x+η)) η s u = exp (s*η)^n * orbit f η s u := by
  cases s with
  | zero => simp [Wronskian.orbit]
  | succ s =>
    unfold Wronskian.orbit
    rw [prod_range_succ,prod_range_succ' (f := fun i : ℕ => f (u+i*η)) s]
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have h : ∀ i : ℕ, u+i*η+η=u+((i+1:ℕ):ℂ)*η := by
      intro i; push_cast; ring
    simp only [h,hf.sign hv]
    ring

#print axioms joint
#print axioms Hit.orbit
#print axioms orbit_step
end XXZ.StringsIX.Wronskian
end
