import AFEExchange
import Bridge.ExtraAxisLine

/-! Lemma 2.5 (ii). Equal coefficients and successive differences describe
the subspace and the quotient. All equations use the unnormalized weight. -/
noncomputable section
namespace XXZ.Reading.AFE
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (Space State depth opposite inc quot)
open XXZ.Reading.RLL
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w r : ℂ} {φ : ℂ → ℂ}

open AnnalsGibbs.Distinct.ColumnTrace
open AnnalsGibbs.TBA.Bridge
open AnnalsGibbs.TBA.Bridge.ExtraAxis (freshF diagF offF local_up local_down)
open Function (update update_self update_idem)

theorem weight_zero (hφ : φ = sinh ∨ φ = sin ∨ φ = id) : φ 0 = 0 := by
  rcases hφ with rfl|rfl|rfl <;> simp

theorem weight_law (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (v a b : ℂ) :
    φ (v+a) * φ (v+b) - φ a * φ b = φ (v+(a+b)) * φ v := by
  rcases hφ with rfl|rfl|rfl
  · exact Singlet.difference (Physical.sinh 0) v a b
  · exact Singlet.difference (Physical.sin 0) v a b
  · exact Singlet.difference Physical.linear v a b

variable {ι : Type} [DecidableEq ι] {l : ℕ}

/-- The matrix at a site and the action on spin coordinates agree, including the
two endpoints where an off-diagonal coefficient vanishes. -/
theorem local_gate (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (M : ℕ) (η v : ℂ)
    (i : ι) (x : ι → Bool) (f : Aux ι) (q : State M) :
    (localL φ M η v *ᵥ fun r => f r.1.val (update x i r.2)) q =
      localAction φ M η v i f q.1.val (update x i q.2) := by
  have h0 := weight_zero hφ
  have hL (g : State M → ℂ) :
      (localL φ M η v *ᵥ g) q = φ (v+((M-depth q:ℕ):ℂ)*η) * g q +
        φ (depth q*η) * g (opposite q) := by
    simp [Matrix.mulVec,dotProduct,localL,add_mul,Finset.sum_add_distrib]
  rw [hL]
  obtain ⟨⟨k,hk⟩,b⟩ := q
  have h : k ≤ M := by omega
  cases b
  · simp [depth,opposite,local_up h0 η v i f h (update_self i false x)]
  rw [local_down h0 η v i f h (update_self i true x)]
  simp only [depth,opposite,ite_true,update_idem,show M-(M-k)=k by omega]
  rcases h.eq_or_lt with he|he
  · simp [he,h0]
  rw [min_eq_left (by omega : k+1 ≤ M)]

def productAt (φ : ℂ → ℂ) (M : ℕ) (η v : ℂ) (i : ι) (f : Space ι) : Space ι :=
  fun b => localAction φ M η v i (freshF φ η (v+M*η) i f b)

theorem spin_one (φ : ℂ → ℂ) (η v : ℂ) (i : ι) (f : Space ι) (b : Bool) (l : ℕ)
    (x : ι → Bool) :
    freshF φ η v i f b l x =
      localAction φ 1 η v i (fun k => f (decide (k = 1)) l) b.toNat x := by
  cases b <;> cases hx : x i <;> simp [freshF,localAction,hx]

theorem symmetric (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (η v : ℂ) (i : ι)
    (f : Aux ι) (b : Bool) (hl : l ≤ M) (x : ι → Bool) :
    productAt φ M η v i (inc f) b l x =
      φ (v+M*η) * inc (localAction φ (M+1) η v i f) b l x :=
  ExtraAxis.symmetric (weight_zero hφ) (weight_law hφ) η v i f b hl x

theorem quotient (hφ : φ = sinh ∨ φ = sin ∨ φ = id) (η v : ℂ) (i : ι)
    (f : Space ι) (hl : l < M) (x : ι → Bool) :
    quot (productAt φ M η v i f) l x =
      φ (v+((M+1:ℕ):ℂ)*η) * localAction φ (M-1) η v i (quot f) l x := by
  have h0 := weight_zero hφ
  have hd := weight_law hφ
  have hu : M-(l+1) ≤ M := by omega
  have hd₁ := diagF hd η v hu
  have hf := offF hd η v hu
  rw [show M-(M-(l+1)) = l+1 by omega,show M-(l+1)+1 = M-l by omega] at hd₁ hf
  unfold quot productAt
  cases hx : x i
  · rw [local_up h0 _ _ _ _ hl.le hx, local_up h0 _ _ _ _ hl hx, local_up h0 _ _ _ _ (by omega) hx]
    simp only [ExtraAxis.fresh_eq,hx,update_self,update_idem,
      (Function.update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,Nat.succ_sub_one,
      show M-1-l=M-(l+1) by omega]
    have hq := offF hd η v hl.le
    cases l with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,h0] at hq ⊢
      linear_combination -f true 0 x * hd₁ + f false 0 (update x i true) * hq
    | succ l =>
      simp only [Nat.add_sub_cancel]
      linear_combination -f true (l+1) x * hd₁ + f false (l+1) (update x i true) * hq
  · rw [local_down h0 _ _ _ _ hl.le hx, local_down h0 _ _ _ _ hl hx,
      local_down h0 _ _ _ _ (by omega) hx]
    simp only [ExtraAxis.fresh_eq,hx,update_self,update_idem,
      (Function.update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,
      Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,show M-1-l=M-(l+1) by omega]
    linear_combination f false (l+1) x * diagF hd η v hl.le -
      f true (l+1) (update x i false) * hf

section Exact
omit [DecidableEq ι]

theorem inc_injective (f g : Aux ι)
    (h : ∀ b k, k ≤ M → ∀ x, inc f b k x = inc g b k x) :
    ∀ k, k ≤ M+1 → ∀ x, f k x = g k x := by
  rintro (_ | k) hk x
  · exact h false 0 (Nat.zero_le _) x
  · exact h true k (by omega) x

theorem quot_surjective (g : Aux ι) : ∃ f : Space ι, quot f = g := by
  refine ⟨fun b => if b then g else 0, ?_⟩
  funext l x
  simp [quot]

theorem quotient_kernel (f : Space ι) :
    (∀ k, k < M → ∀ x, quot f k x = 0) ↔
      ∃ g : Aux ι, ∀ b k, k ≤ M → ∀ x, f b k x = inc g b k x := by
  constructor
  · intro h
    refine ⟨fun k => if k ≤ M then f false k else f true M, ?_⟩
    intro b k hk x
    cases b
    · simp [inc,hk]
    · rcases hk.eq_or_lt with rfl|hk
      · simp [inc]
      · simpa [inc,show k+1 ≤ M by omega] using sub_eq_zero.mp (h k hk x)
  · rintro ⟨g,hg⟩ k hk x
    rw [quot,hg true k hk.le,hg false (k+1) hk]
    simp [inc]

#print axioms inc_injective
#print axioms quot_surjective
#print axioms quotient_kernel
end Exact

#print axioms local_gate
#print axioms spin_one
#print axioms symmetric
#print axioms quotient
end XXZ.Reading.AFE
end
