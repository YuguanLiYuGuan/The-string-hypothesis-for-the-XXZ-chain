import ProofLimitProjection
/-! Polynomial functions of the exponential and boundary coordinates. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open MvPolynomial
def Poly {X σ : Type} (Z : X → σ → ℂ) (f : X → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℂ, ∀ x, eval (Z x) p = f x
def Mode {X σ : Type} (Z : X → σ → ℂ) (f : X → ℂ) : Prop :=
  Poly Z (fun x => Complex.exp (f x)) ∧ Poly Z (fun x => Complex.exp (-f x))

variable {X σ ι : Type} {Z : X → σ → ℂ} {f g : X → ℂ}

theorem Poly.const (Z : X → σ → ℂ) (c : ℂ) : Poly Z (fun _ => c) :=
  ⟨C c,fun _ => eval_C c⟩
theorem Poly.proj (Z : X → σ → ℂ) (i : σ) : Poly Z (fun x => Z x i) :=
  ⟨MvPolynomial.X i,fun _ => eval_X i⟩
theorem Poly.add (h : Poly Z f) (k : Poly Z g) : Poly Z (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a + b,fun x => by rw [map_add,ha,hb]⟩

theorem Poly.sub (h : Poly Z f) (k : Poly Z g) : Poly Z (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a - b,fun x => by rw [map_sub,ha,hb]⟩

theorem Poly.mul (h : Poly Z f) (k : Poly Z g) : Poly Z (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a * b,fun x => by rw [map_mul,ha,hb]⟩

theorem Poly.neg (h : Poly Z f) : Poly Z (fun x => -f x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,fun x => by rw [map_neg,ha]⟩

theorem Poly.sum {F : X → ι → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Poly Z (fun x => F x i)) :
    Poly Z (fun x => ∑ i ∈ s, F x i) := by
  classical
  choose! p hp using h
  refine ⟨∑ i ∈ s, p i,fun x => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => hp i hi x)

theorem Poly.prod {F : X → ι → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Poly Z (fun x => F x i)) :
    Poly Z (fun x => ∏ i ∈ s, F x i) := by
  classical
  choose! p hp using h
  refine ⟨∏ i ∈ s, p i,fun x => ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i hi => hp i hi x)

theorem Mode.neg (h : Mode Z f) : Mode Z (fun x => -f x) :=
  ⟨h.2,by simp only [neg_neg]; exact h.1⟩
theorem Mode.add (h : Mode Z f) (k : Mode Z g) : Mode Z (fun x => f x + g x) := by
  constructor
  · simp only [Complex.exp_add]
    exact h.1.mul k.1
  · simp only [neg_add,Complex.exp_add]
    exact h.2.mul k.2
theorem Mode.sub (h : Mode Z f) (k : Mode Z g) : Mode Z (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg
theorem Mode.sinh (h : Mode Z f) : Poly Z (fun x => Complex.sinh (f x)) := by
  simpa only [Complex.sinh,div_eq_mul_inv] using (h.1.sub h.2).mul (Poly.const Z 2⁻¹)
theorem Mode.cosh (h : Mode Z f) : Poly Z (fun x => Complex.cosh (f x)) := by
  simpa only [Complex.cosh,div_eq_mul_inv] using (h.1.add h.2).mul (Poly.const Z 2⁻¹)

#print axioms Poly.sum
#print axioms Poly.prod
#print axioms Mode.sinh
#print axioms Mode.cosh
end XXZ.Annals55.Coordinate
end
