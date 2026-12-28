import XXZ.FcWronskian

/-! Every low coefficient of (F) is represented by a single ordered
polynomial expression in the n coefficients of Q and n coefficients of T. -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

variable {κ : Type*}

private def Scalar (f : (κ → ℂ) → ℂ) : Prop := ∃ p : FcExpr κ, ∀ x, f x = p.eval x

private theorem scalar_const (a : ℂ) : Scalar (κ := κ) (fun _ => a) :=
  ⟨.const a, fun _ => rfl⟩

private theorem scalar_var (i : κ) : Scalar (fun x : κ → ℂ => x i) :=
  ⟨.var i, fun _ => rfl⟩

private theorem scalar_add {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.add p q, fun x => congrArg₂ (·+·) (hp x) (hq x)⟩

private theorem scalar_mul {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.mul p q, fun x => congrArg₂ (·*·) (hp x) (hq x)⟩

private theorem scalar_sub {f g : (κ → ℂ) → ℂ} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    scalar_add hf (scalar_mul (scalar_const (-1)) hg)

private theorem scalar_sum {α : Type*} (s : Finset α) (f : α → (κ → ℂ) → ℂ)
    (h : ∀ i, Scalar (f i)) : Scalar (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalar_const (κ := κ) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact scalar_add (h i) ih

private def Family (p : (κ → ℂ) → ℂ[X]) : Prop := ∀ i, Scalar (fun x => (p x).coeff i)

private theorem family_const (a : ℂ[X]) : Family (κ := κ) (fun _ => a) :=
  fun i => scalar_const (a.coeff i)

private theorem family_C {a : (κ → ℂ) → ℂ} (ha : Scalar a) : Family (fun x => C (a x)) := by
  intro i
  cases i with
  | zero => simpa using ha
  | succ n => simpa using scalar_const (κ := κ) 0

private theorem family_add {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x + q x) := by
  intro i
  simp only [coeff_add]
  exact scalar_add (hp i) (hq i)

private theorem family_sub {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x - q x) := by
  intro i
  simp only [coeff_sub]
  exact scalar_sub (hp i) (hq i)

private theorem family_mul {p q : (κ → ℂ) → ℂ[X]} (hp : Family p) (hq : Family q) :
    Family (fun x => p x * q x) := by
  intro i
  simp only [coeff_mul]
  exact scalar_sum _ (fun k : ℕ × ℕ => fun x => (p x).coeff k.1 * (q x).coeff k.2)
    (fun k => scalar_mul (hp k.1) (hq k.2))

private theorem family_reduce (z : ℂ) (n : ℕ) (a : ℂ) (v : Fin n → κ) :
    Family (fun x => (reduce z n a (x ∘ v)).1) ∧ Family (fun x => (reduce z n a (x ∘ v)).2) := by
  induction n with
  | zero => exact ⟨family_const _, family_const _⟩
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun i => v i.succ)
    exact ⟨family_add (family_mul (family_const (argSum z)) h) k,
      family_sub (family_C (scalar_var (v 0))) (family_mul (family_const (argProd z)) h)⟩

private theorem family_site (n : ℕ) (z : ℂ) : Family (site n z) := by
  obtain ⟨a,b⟩ := family_reduce (κ := Index n) z n 1 Sum.inl
  obtain ⟨c,d⟩ := family_reduce (κ := Index n) z n 0 Sum.inr
  unfold site product divided
  simp only [pow_two]
  exact family_add
    (family_add (family_add
      (family_mul (family_const (argProd z)) (family_mul a a))
      (family_mul (family_mul (family_const (argSum z)) a) b)) (family_mul b b))
    (family_mul (family_const (1+X)) (family_sub (family_mul c b) (family_mul d a)))

/-- Use the same ordered expressions for the scalar and operator evaluations. -/
def expressions (n : ℕ) (z : ℂ) (i : Index n) : FcExpr (Index n) :=
  Classical.choose (family_site n z (finSumFinEquiv i).val)

theorem mapCoeff_eq (n : ℕ) (z : ℂ) (x : Index n → ℂ) (i : Index n) :
    mapCoeff n z x i = (expressions n z i).eval x :=
  Classical.choose_spec (family_site n z (finSumFinEquiv i).val) x

end XXZ.Step37.FcWronskian
