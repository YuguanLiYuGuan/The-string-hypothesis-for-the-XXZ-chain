import XXZ.Paper93BIActual
import XXZ.Paper93BIDistances

/-! The radius of the ball in 3.7 remains an explicit hypothesis.
Simplicity and coprimality at the homogeneous centre itself are proved. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Site
variable {n m d : ℕ} {A B : Word n → ℂ → ℂ[X]} {O : Mat n} {H : ℂ → FcMat n}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}

theorem data_bounds (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℕ, ∀ {n d : ℕ}, 1 ≤ n → d.Coprime m →
      ∀ {O : Mat n} {H : ℂ → FcMat n} {A B : Word n → ℂ → ℂ[X]}
        {τ : Word n → ℂ → ℂ → ℂ}, Homogeneous n m d O H A B τ →
      ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
      ∀ i : Word n, ∃ k : ℕ, k ≤ n ∧ ∃ hf : (f i).IsMonicOfDegree (2*k),
        (∀ u : polynomialFibre k (f i), IsCoprime u.val.1 u.val.2) ∧
        (∀ z, (f i).IsRoot z → ‖z‖ ≤ (2*(n:ℝ))^c ∧ (derivative (f i)).eval z ≠ 0) ∧
        (∀ a : ℝ, GoodBall k (f i) (exp (-(a*n*log (2*n)))) →
          (∀ z, (f i).IsRoot z → exp (-((a+(c:ℝ)+1)*n*log (2*n))) ≤ ‖(derivative (f i)).eval z‖) ∧
          ∀ l : Fin (2*k), (∑ j ∈ univ.erase l, |log ‖CT.rootList hf l-CT.rootList hf j‖|) ≤
            (a+5*((c:ℝ)+1))*n*log (2*n)) := by
  obtain ⟨c,hc⟩ := HQ.group_power m
  refine ⟨c,?_⟩
  intro n d hn hd O H A B τ h R f P hr ha i
  obtain ⟨k,hk,hf,hcop,hz⟩ := attached_simple hr ha (by omega) i
  have hu (z) (ht : (f i).IsRoot z) : ‖z‖ ≤ (2*(n:ℝ))^c :=
    (HQ.group_root hn hm hd h ha i ht).trans (hc n hn)
  exact ⟨k,hk,hf,hcop,fun z ht => ⟨hu z ht,hz z ht⟩,
    fun _ hb => ⟨fun z ht => derivative_at hn hf hb ht (hu z ht),distances_at hn hk hf hb hu⟩⟩

theorem actual_simple (n m d : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (O : Mat n) (H : ℂ → FcMat n) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ) (R f P : Word n → ℂ[X]),
      Homogeneous n m d O H A B τ ∧ CT.Realized A τ m d R f P ∧ CT.Attached A B m d R f P ∧
      ∀ i : Word n, ∃ k : ℕ, k ≤ n ∧ (f i).IsMonicOfDegree (2*k) ∧
        (∀ u : polynomialFibre k (f i), IsCoprime u.val.1 u.val.2) ∧
        ∀ z, (f i).IsRoot z → (derivative (f i)).eval z ≠ 0 := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn hm hd
  exact ⟨O,H,A,B,τ,R,f,P,h,hr,ha,attached_simple hr ha (by omega)⟩

end XXZ.Paper93B.Centre
