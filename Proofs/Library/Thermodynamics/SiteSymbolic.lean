import XXZ.PhaseFourSiteEquation

/-! A fixed ordered polynomial expression in transfer matrices
and site coefficients. The scalar coefficients are allowed to be
meromorphic in η. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe

variable {n m d : ℕ} {z : ℂ}
    {θ : Shifts (2*n)} {v : Word n → ℂ} {τ : ℂ → ℂ}

abbrev Symbol (n : ℕ) := {f : ℂ → ℂ // Meromorphic f} ⊕ (Var n 0 ⊕ ℂ)
abbrev Formula (n : ℕ) := Var n 0 → FcExpr (Symbol n)

def observed (n : ℕ) (z : ℂ) (θ : Shifts (2*n)) (τ : ℂ → ℂ) : Symbol n → ℂ :=
  Sum.elim (fun f => f.val z) (Sum.elim (fcSiteCoordinates n θ) τ)

def operators (n : ℕ) (q : ℂ × Shifts (2*n)) : Symbol n → Sq n ℂ :=
  Sum.elim (fun f => f.val q.1 • 1) (inputs n q.1 q.2)

def recovered (P : Formula n) : ShiftOps n := fun q j => (P j).matrix (operators n q)

private theorem joint_entries {F : ℂ × Shifts (2*n) → Sq n ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun q => F q i j) (z,0)) : AnalyticAt ℂ F (z,0) := by
  have hf : F = ∑ i, ∑ j, fun q => F q i j • Matrix.single i j (1 : ℂ) := by
    funext q
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

theorem finite_transfer (hs : sinh z ≠ 0) (u : ℂ) :
    FinitePole z (n:=n)
      (fun q => inhomogeneousSectorTransfer (2*n) n q.1 q.2 u) := by
  apply FinitePole.of_analytic
  apply joint_entries
  exact Step60.Free.Physical.entry n (L:=2*n) (z:=(z,(0:Shifts (2*n))))
    (η:=Prod.fst) analyticAt_fst hs (δ:=Prod.snd) analyticAt_snd (u:=fun _ => u) analyticAt_const

theorem recovered_poles (P : Formula n) (hs : sinh z ≠ 0) : ShiftPoles z (recovered P) := by
  intro j
  apply FinitePole.expression (P j) (M:=operators n)
  rintro (f|k|u)
  · exact (FinitePole.of_analytic (analyticAt_const (v:=(1 : Sq n ℂ)))).scale (f.property z)
  · apply FinitePole.of_analytic
    have ha := analyticAt_pi_iff.mp (fcSiteCoordinates_analyticAt n 0) k
    exact (ha.comp (f:=Prod.snd) (x:=(z,(0:Shifts (2*n)))) analyticAt_snd).smul
      (analyticAt_const (v:=(1 : Sq n ℂ)))
  exact finite_transfer hs u

theorem recovered_reads (P : Formula n) (z : ℂ) : Reads (recovered P) z := by
  filter_upwards with w
  let sub : Symbol n → FcExpr (Var n 0 ⊕ ℂ) :=
    Sum.elim (fun f => FcExpr.const (f.val w)) FcExpr.var
  refine ⟨fun j => (P j).subst sub,Eventually.of_forall fun t j => ?_⟩
  rw [matrix_subst,recovered]
  apply congrArg (P j).matrix
  funext a
  cases a <;> rfl

theorem recovered_action (P : Formula n)
    (he : ∀ u, inhomogeneousSectorTransfer (2*n) n z θ u *ᵥ v = τ u • v) (j : Var n 0) :
    recovered P (z,θ) j *ᵥ v = (P j).eval (observed n z θ τ) • v := by
  apply ((P j).eigen (l:=0) (by intro; simp) ?_).2
  rintro (f|k|u)
  · change (f.val z • (1:Sq n ℂ)) *ᵥ v = _
    rw [smul_mulVec,one_mulVec];rfl
  · change (fcSiteCoordinates n θ k • (1:Sq n ℂ)) *ᵥ v = _
    rw [smul_mulVec,one_mulVec];rfl
  exact he u

end XXZ.Step61.Site

end



