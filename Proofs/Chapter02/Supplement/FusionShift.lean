import AFGLocal

/-! Move the origin of the fusion recurrence to u_i. The edge factor,
including the inverse boundary product for negative i, occurs only once. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s c Q τ : ℂ → ℂ} {η : ℂ} {e : Ends} {L : ℕ} {z : ℂ}

variable {t : ℝ} {M : ℕ} {q : Fin (M+1) → ℂ}

private theorem origin_step (e : Ends) (s c : ℂ → ℂ) (t : ℝ) (L : ℕ)
    (τ : ℂ → ℂ) (v : ℂ) (n : ℕ) :
    Inv.fusedT e s c t L τ 0 (n+2) (2*v) =
      (e.d s c (t*Complex.I) L (v+n*(t*Complex.I)))⁻¹ *
      (τ (v+n*(t*Complex.I)) * Inv.fusedT e s c t L τ 0 (n+1) (2*v) -
       e.a s c (t*Complex.I) L (v+n*(t*Complex.I)) * Inv.fusedT e s c t L τ 0 n (2*v)) := by
  unfold Inv.fusedT
  simp only [Nat.sub_zero, show 2*v/2 = v by ring]
  rw [fusedOp,Nat.zero_add]
  rfl

/-- The two sides represent the same meromorphic function at every z. -/
theorem Weight.shift (h : Weight s c) (sol : Bax.Solves e s c (t*Complex.I) L τ q)
    (i : ℤ) (n : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, F e s c (t*Complex.I) L (Bax.poly s c q e) i (i+n) w =
      factor e s c (t*Complex.I) i w *
        Inv.fusedT e s c t L τ 0 n (2*u (t*Complex.I) i w) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine Eventually.of_forall fun w => ?_
    simp [F_self,Inv.fusedT,fusedOp]
  | one =>
    filter_upwards [F_one (h.poly e q) sol.ne e s c (t*Complex.I) L i z] with w hw
    rw [Nat.cast_one,hw]
    rfl
  | more n ih ih' =>
    let η := (t:ℂ)*Complex.I
    have hr := h.recurrence sol (i:=i) (j:=i+n) (by omega) z
    filter_upwards [ih, ih', hr, good e h.ds h.dc h.s0 h.c0 h.sn η L (i+n) z]
      with w hn hn' hw hd
    have hu : u η (i+n) w = u η i w + n*η := by unfold u; push_cast; ring
    have hdn := hd.2
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← add_assoc] at hn' ⊢
    rw [origin_step, ← hu, mul_left_comm]
    apply mul_left_cancel₀ hdn
    rw [hw,hn',hn,mul_inv_cancel_left₀ hdn]
    ring

#print axioms Weight.shift
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
