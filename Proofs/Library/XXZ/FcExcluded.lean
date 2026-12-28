import XXZ.FcPairingFactors
import XXZ.FcSitesShifts
import Mathlib.Algebra.MvPolynomial.Eval

/-! Regularity in ordered Baxter roots. Each factor is a polynomial in
the ordered roots and the complementary coefficients. Nonvanishing is
tested separately, so the test points need not themselves be regular. -/

noncomputable section
open MvPolynomial Complex
namespace XXZ.Step37.FcPairing
open FcWronskian

variable {σ : Type}
def imposed (P : (σ → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ w, eval w p ≠ 0 → P w

theorem imposed_of (p : MvPolynomial σ ℂ) (w : σ → ℂ) (h : eval w p ≠ 0) :
    imposed (fun x => eval x p ≠ 0) :=
  ⟨p,fun e => h (e ▸ map_zero _),fun _ => id⟩

theorem imposed.imp {P U : (σ → ℂ) → Prop} (hp : imposed P) (h : ∀ w, P w → U w) :
    imposed U := by
  obtain ⟨p,hp,hq⟩ := hp
  exact ⟨p,hp,fun w hw => h w (hq w hw)⟩

theorem imposed.and {P U : (σ → ℂ) → Prop} (hp : imposed P) (hu : imposed U) :
    imposed (fun w => P w ∧ U w) := by
  obtain ⟨p,hp,hq⟩ := hp
  obtain ⟨u,hu,hv⟩ := hu
  refine ⟨p*u,mul_ne_zero hp hu,fun w hw => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hw
  exact ⟨hq w hw.1,hv w hw.2⟩

theorem imposed_all {ι : Type} [Fintype ι] {P : (σ → ℂ) → ι → Prop}
    (h : ∀ i, imposed (fun x => P x i)) : imposed (fun x => ∀ i, P x i) := by
  choose p hp hs using h
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr fun i _ => hp i, fun w hw i => hs i w ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  exact hw i (Finset.mem_univ _)

def horner (X : MvPolynomial σ ℂ) : (n : ℕ) → (Fin n → MvPolynomial σ ℂ) → MvPolynomial σ ℂ
  | 0, _ => 0
  | n+1, t => X * horner X n (fun i => t i.succ) + t 0

theorem horner_eval (y : MvPolynomial σ ℂ) (n : ℕ) (t : Fin n → MvPolynomial σ ℂ)
    (w : σ → ℂ) :
    eval w (horner y n t) = (input n 0 (eval w ∘ t)).eval (eval w y) := by
  induction n with
  | zero => simp [horner,input]
  | succ n ih =>
    simp only [horner,map_add,map_mul, ih, input,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
    rfl

variable {n : ℕ}

theorem impose_T (i : Fin n) :
    imposed (fun w : Index n → ℂ => (input n 0 (w ∘ Sum.inr)).eval (w (.inl i)) ≠ 0) := by
  let p := horner (X (Sum.inl i : Index n)) n (fun j => X (.inr j))
  have h (w : Index n → ℂ) : eval w p = (input n 0 (w ∘ Sum.inr)).eval (w (.inl i)) := by
    simp only [p,horner_eval,eval_X, Function.comp_def]
  let w : Index n → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hw : eval w p ≠ 0 := by
    rw [h]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => simp [w,input]
  exact (imposed_of p w hw).imp (fun u hu => by rwa [← h])

theorem impose_injective (n : ℕ) :
    imposed (fun w : Index n → ℂ => Function.Injective (fun i => w (.inl i))) := by
  suffices h : imposed (fun w : Index n → ℂ =>
      ∀ i j : Fin n, w (.inl i) = w (.inl j) → i = j) from h.imp (fun _ hh => fun {_ _} => hh _ _)
  apply imposed_all
  intro i
  apply imposed_all
  intro j
  by_cases h : i = j
  · exact ⟨1,one_ne_zero,fun _ _ _ => h⟩
  let p : MvPolynomial (Index n) ℂ := X (.inl i) - X (.inl j)
  exact ⟨p, sub_ne_zero.mpr (fun e => h (Sum.inl.inj (X_injective e))),
    fun w hw e => (hw (by simp [p,e])).elim⟩

/-- Paired elimination of the two shifts without square roots. -/
def shifted (e z b : ℂ) := (z - (cosh (2*e)-1)/2)^2 -
  (2*cosh (2*e)*z + (cosh (2*e)-1))*b + b^2

theorem shifted_eq (e v b : ℂ) :
    shifted e (s v) b = (s (v+e)-b)*(s (v-e)-b) := by
  have h := argSum_eval v (2*e)
  have k := argProd_eval v (2*e)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h k
  simp only [argSum,argProd,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_pow] at h k
  unfold shifted
  rw [h,k]
  ring

theorem impose_shift {η : ℂ} (hη : sinh η ≠ 0) (i j : Fin n) :
    imposed (fun w : Index n → ℂ => shifted η (w (.inl i)) (w (.inl j)) ≠ 0) := by
  let a : MvPolynomial (Index n) ℂ := X (.inl i)
  let b : MvPolynomial (Index n) ℂ := X (.inl j)
  let p := (a - C ((cosh (2*η)-1)/2))^2 -
    (C (2*cosh (2*η))*a + C (cosh (2*η)-1))*b + b^2
  have he (w : Index n → ℂ) : eval w p = shifted η (w (.inl i)) (w (.inl j)) := by
    simp [p,a,b,shifted]
  refine (imposed_of p 0 ?_).imp (fun w hw => by rwa [← he])
  rw [he]
  have hz := shifted_eq η 0 0
  simp [s] at hz
  simpa only [Pi.zero_apply,hz] using mul_ne_zero (pow_ne_zero 2 hη) (pow_ne_zero 2 hη)

end XXZ.Step37.FcPairing
