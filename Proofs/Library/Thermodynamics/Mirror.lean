import XXZ.PhaseFourRayProduct

/-! A shift by iπ acts on the Wronskian input by x ↦ −1−x.
Both signs matter, including the one on the second polynomial. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Mirror
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det
variable {n : ℕ}

def reflect (n : ℕ) (p : ℂ[X]) := C ((-1:ℂ)^n) * p.comp (-1-X)

theorem eval_reflect (n : ℕ) (p : ℂ[X]) (x : ℂ) :
    (reflect n p).eval x = (-1:ℂ)^n * p.eval (-1-x) := by
  simp [reflect,eval_comp]

theorem twice (p : ℂ[X]) : reflect n (reflect n p) = p := by
  apply Polynomial.funext
  intro x
  rw [eval_reflect,eval_reflect,show -1-(-1-x)=x by ring,←mul_assoc,←mul_pow]
  simp

theorem tops (a : ℂ) (u : Fin n → ℂ) :
    (reflect n (input n a u)).coeff n = a ∧
    ∀ k : ℕ, n < k → (reflect n (input n a u)).coeff k = 0 := by
  induction n with
  | zero => simp [reflect,input,coeff_C]; omega
  | succ n ih =>
    let u' := fun i : Fin n => u i.succ
    have he : reflect (n+1) (input (n+1) a u) =
        (1+X)*reflect n (input n a u') + C ((-1:ℂ)^(n+1)*u 0) := by
      rw [input]
      simp only [reflect,add_comp,mul_comp,X_comp,C_comp,pow_succ,map_mul,map_neg,map_one,u']
      ring
    rw [he,add_mul,one_mul]
    constructor
    · rw [coeff_add,coeff_C_of_ne_zero (Nat.succ_ne_zero _),coeff_add,
        coeff_X_mul,(ih u').2 _ (by omega),(ih u').1,zero_add,add_zero]
    rintro (_|k) hk
    · omega
    rw [coeff_add,coeff_C_of_ne_zero (Nat.succ_ne_zero _),coeff_add,
      coeff_X_mul,(ih u').2 _ (by omega),(ih u').2 _ (by omega),add_zero,add_zero]

def transform (w : Index n → ℂ) : Index n → ℂ :=
  Sum.elim (fun j => (reflect n (Q n w)).coeff j.val)
    (fun j => -((reflect n (T n w)).coeff j.val))

theorem flipQ (w : Index n → ℂ) : Q n (transform w) = reflect n (Q n w) := by
  ext k
  unfold Q
  rcases lt_trichotomy k n with h|rfl|h
  · exact input_low n _ _ ⟨k,h⟩
  · rw [input_top,(tops _ _).1]
  rw [input_high n _ _ _ h,(tops _ _).2 _ h]

theorem flipT (w : Index n → ℂ) : T n (transform w) = -reflect n (T n w) := by
  ext k
  unfold T
  rw [coeff_neg]
  rcases lt_trichotomy k n with h|rfl|h
  · exact input_low n _ _ ⟨k,h⟩
  · rw [input_top,(tops _ _).1,neg_zero]
  rw [input_high n _ _ _ h,(tops _ _).2 _ h,neg_zero]

theorem inject {v w : Index n → ℂ} (hq : Q n v = Q n w) (ht : T n v = T n w) :
    v = w := by
  funext i
  cases i with
  | inl j => exact (input_low n 1 (v ∘ Sum.inl) j).symm.trans ((congrArg (fun q : ℂ[X] => q.coeff j.val) hq).trans (input_low n 1 _ j))
  | inr j => exact (input_low n 0 (v ∘ Sum.inr) j).symm.trans ((congrArg (fun q : ℂ[X] => q.coeff j.val) ht).trans (input_low n 0 _ j))

theorem involutive : Function.Involutive (transform (n:=n)) := by
  intro w
  apply inject
  · rw [flipQ,flipQ,twice]
  rw [flipT,flipT,show reflect n (-reflect n (T n w)) = -T n w by
    conv_rhs => rw [←twice (n:=n) (T n w)]
    simp [reflect],neg_neg]

theorem affine_input (a t : ℂ) (w v : Fin n → ℂ) :
    input n a (w+t • v) = input n a w + C t * input n 0 v := by
  induction n with
  | zero => simp [input]
  | succ n ih =>
    rw [input,show (fun j : Fin n => (w+t • v) j.succ) =
        (fun j => w j.succ)+t • (fun j => v j.succ) from rfl,ih,input,input]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    ring

theorem affine_reflect (a t : ℂ) (w v : Fin n → ℂ) :
    reflect n (input n a (w+t • v)) =
      reflect n (input n a w) + C t * reflect n (input n 0 v) := by
  rw [affine_input]
  simp only [reflect,add_comp,mul_comp,C_comp]
  ring

def diff (v : Index n → ℂ) : Index n → ℂ :=
  Sum.elim (fun j => (reflect n (input n 0 (v ∘ Sum.inl))).coeff j.val)
    (fun j => -((reflect n (input n 0 (v ∘ Sum.inr))).coeff j.val))

theorem affine (w v : Index n → ℂ) (t : ℂ) :
    transform (w+t • v) = transform w+t • diff v := by
  have he (f : Fin n → Index n) : (w+t • v) ∘ f = w ∘ f + t • (v ∘ f) := rfl
  funext i
  cases i <;>
    simp only [transform,diff,Q,T,he,affine_reflect,Sum.elim_inl,Sum.elim_inr,
      coeff_add,coeff_C_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end XXZ.Step65.Mirror
end
