import AFGDet

/-! Lemma 2.2, regularity of the fusion determinants. Use analytic
representatives on punctured neighbourhoods, so no choice of value
for a quotient with vanishing denominator affects the conclusion. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s c Q τ : ℂ → ℂ} {η : ℂ} {e : Ends} {L : ℕ} {z : ℂ}

theorem sinh_weight : Weight Complex.sinh Complex.cosh :=
  ⟨by fun_prop,by fun_prop,Complex.sinh_zero,by simp,
    ⟨(Real.pi/2:ℂ)*Complex.I, by rw [Complex.sinh_mul_I,Complex.sin_pi_div_two]; simp⟩⟩

theorem sin_weight : Weight Complex.sin Complex.cos :=
  ⟨by fun_prop,by fun_prop,Complex.sin_zero,by simp,
    ⟨(Real.pi/2:ℂ), by rw [Complex.sin_pi_div_two]; simp⟩⟩

theorem rational_weight : Weight id (fun _ => 1) :=
  ⟨differentiable_id,differentiable_const _,rfl,one_ne_zero,⟨1,one_ne_zero⟩⟩

theorem Weight.meromorphic_factor (h : Weight s c) (e : Ends) (η : ℂ) (i : ℤ) (z : ℂ) :
    MeromorphicAt (factor e s c η i) z := by
  have hh (j : ℤ) : MeromorphicAt (step e s c η j) z := by
    cases e with
    | per κ hk => exact MeromorphicAt.const _ _
    | op a b =>
      have hb := BEnd_diff η a b h.ds h.dc
      have h₁ : Differentiable ℂ (fun w => BEnd s c η a b (u η j w)) := by unfold u; fun_prop
      have h₂ : Differentiable ℂ (fun w => BEnd s c η a b (-u η j w)) := by unfold u; fun_prop
      exact (h₁.analyticAt z).meromorphicAt.div (h₂.analyticAt z).meromorphicAt
  cases i with
  | ofNat n => exact MeromorphicAt.fun_prod (s:=Finset.range n) fun k _ => hh k
  | negSucc n =>
    exact (MeromorphicAt.fun_prod (s:=Finset.range (n+1)) fun k _ => hh (.negSucc k)).inv

theorem Weight.meromorphic_edge (h : Weight s c) (e : Ends) (η : ℂ) (L : ℕ) (i : ℤ) (z : ℂ) :
    MeromorphicAt (edge e s c η L i) z := by
  have ds := h.ds
  cases e with
  | per κ hk =>
    simp only [show edge (.per κ hk) s c η L i =
      (fun w => κ ^ (-i) * s (u η i w) ^ L) from funext (edge_per hk s c η L i)]
    exact ((show Differentiable ℂ (fun w => κ ^ (-i) * s (u η i w) ^ L) by
      unfold u; fun_prop).analyticAt z).meromorphicAt
  | op a b =>
    have hb := BEnd_diff η a b h.ds h.dc
    have h₁ : Differentiable ℂ (fun w => s (2*u η i w) * s (u η i w) ^ (2*L)) := by
      unfold u; fun_prop
    have h₂ : Differentiable ℂ (fun w => BEnd s c η a b (-u η i w)) := by unfold u; fun_prop
    rw [funext (edge_op a b s c η L i)]
    exact ((h.meromorphic_factor (.op a b) η i z).mul (h₁.analyticAt z).meromorphicAt).div
      (h₂.analyticAt z).meromorphicAt

theorem Weight.meromorphic_F (h : Weight s c) (hQ : Differentiable ℂ Q)
    (e : Ends) (η : ℂ) (L : ℕ) (i j : ℤ) (z : ℂ) : MeromorphicAt (F e s c η L Q i j) z := by
  have hm (k : ℤ) : MeromorphicAt (vertex Q η k) z :=
    ((show Differentiable ℂ (vertex Q η k) by unfold vertex u; fun_prop).analyticAt z).meromorphicAt
  unfold F minor term
  exact ((hm i).mul (hm j)).mul (MeromorphicAt.fun_sum fun k _ =>
    (h.meromorphic_edge e η L k z).div ((hm k).mul (hm (k+1))))

/-- The only denominators used are d_i,...,d_{j-2}. Here the analytic
representatives may have different values from the Lean quotients at z. -/
theorem Weight.no_pole (h : Weight s c) {M : ℕ} {q : Fin (M+1) → ℂ}
    (sol : Bax.Solves e s c η L τ q) (i : ℤ) (n : ℕ) (z : ℂ)
    (h0 : ∃ H, AnalyticAt ℂ H z ∧ edge e s c η L i =ᶠ[𝓝[≠] z] H)
    (hcoeff : ∀ k : ℕ, k+2 ≤ n → ∃ A D : ℂ → ℂ, AnalyticAt ℂ A z ∧ AnalyticAt ℂ D z ∧ D z ≠ 0 ∧
      (fun w => e.a s c η L (u η (i+k) w)) =ᶠ[𝓝[≠] z] A ∧
      (fun w => e.d s c η L (u η (i+k) w)) =ᶠ[𝓝[≠] z] D) :
    ∃ G, AnalyticAt ℂ G z ∧ F e s c η L (Bax.poly s c q e) i (i+n) =ᶠ[𝓝[≠] z] G := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun w => ?_⟩
    simp [F_self]
  | one =>
    obtain ⟨H,hH,he⟩ := h0
    exact ⟨H,hH,by simpa using (F_one (h.poly e q) sol.ne e s c η L i z).trans he⟩
  | more n ih ih' =>
    obtain ⟨G,hG,he⟩ := ih (fun k hk => hcoeff k (by omega))
    obtain ⟨G',hG',he'⟩ := ih' (fun k hk => hcoeff k (by omega))
    obtain ⟨A,D,hA,hD,hd,ha',hd'⟩ := hcoeff n le_rfl
    have ht : AnalyticAt ℂ (fun w => τ (u η (i+n) w)) z :=
      (show Differentiable ℂ (fun w => τ (u η (i+n) w)) by
        have d := sol.hol
        unfold u; fun_prop).analyticAt z
    refine ⟨fun w => (τ (u η (i+n) w) * G' w - A w * G w) / D w,
      ((ht.mul hG').sub (hA.mul hG)).div hD hd,?_⟩
    have hr := h.recurrence sol (i:=i) (j:=i+n) (by omega) z
    have hn := (hD.continuousAt.eventually_ne hd).filter_mono (nhdsWithin_le_nhds
      (s:={z}ᶜ))
    filter_upwards [he,he',ha',hd',hr,hn] with w e₁ e₂ e₃ e₄ r hw
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,← add_assoc] at e₂ ⊢
    rw [eq_div_iff hw,mul_comm,← e₄,← e₃,← e₂,← e₁]
    exact r

#print axioms Weight.meromorphic_F
#print axioms Weight.no_pole
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
