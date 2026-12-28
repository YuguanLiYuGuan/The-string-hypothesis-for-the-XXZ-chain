import AFGShift
import Bridge.AxisSplitFused
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! Entrywise continuation of the eigenvalue identity. Use the
meromorphic identity theorem after establishing equality near w = 2,
where all three physical models obey the finite matrix recurrence. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Finset
variable {t a b : ℝ} {M L : ℕ} {q : Fin (M+1) → ℂ} {τ s c v : ℂ → ℂ}
  {e : Lim.Ends} {x : State L} {z : ℂ}

def Entries (A : ℂ → Product.Physical L) :=
  ∀ i j, Meromorphic (fun w => A w i j)

theorem Entries.scale {A : ℂ → Product.Physical L} (h : Entries A)
    {g : ℂ → ℂ} (hg : Meromorphic g) : Entries (fun w => g w • A w) :=
  fun i j z => (hg z).mul (h i j z)

theorem analytic_row (hs : Differentiable ℂ s) (hv : AnalyticAt ℂ v z) (m : ℕ) (η : ℂ)
    (σ : Equiv.Perm (Fin L)) (i j : Fin (m+1)) (a b : Bits L) :
    AnalyticAt ℂ (fun w => rowF s m η (v w) σ i j a b) z := by
  simp only [rowF_entry]
  generalize words σ a = p
  generalize words σ b = q'
  clear a b σ
  induction L generalizing i j with
  | zero => simp [singleF]; exact analyticAt_const
  | succ n ih =>
    rw [← Fin.cons_self_tail p,← Fin.cons_self_tail q']
    simp only [singleF_cons,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun k _ => (ih i k (Fin.tail p) (Fin.tail q')).mul ?_
    simp only [blockF,locF,Matrix.of_apply]
    exact (((hs.analyticAt _).comp (hv.add analyticAt_const)).mul analyticAt_const).add
      analyticAt_const

theorem entries_trace (hs : Differentiable ℂ s) (hv : Differentiable ℂ v) (m L : ℕ)
    (η : ℂ) (φ : ℝ) : Entries (fun w => traceF s m η φ L (v w)) := by
  intro a b z
  simp only [traceF,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact MeromorphicAt.fun_sum fun i _ =>
    (MeromorphicAt.const _ _).mul (analytic_row hs (hv.analyticAt z) m η 1 i i a b).meromorphicAt

theorem entries_open (hs : Differentiable ℂ s) (hv : Differentiable ℂ v) (m L : ℕ)
    (η : ℂ) {A : ℂ → Fin (m+1) → Fin (m+1) → ℂ}
    (ha : ∀ i j, Meromorphic (fun w => A w i j)) :
    Entries (fun w => openF s m η L (v w) (A w)) := by
  intro a b z
  simp only [openF,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul, Matrix.mul_apply]
  exact MeromorphicAt.fun_sum fun i _ => MeromorphicAt.fun_sum fun j _ =>
    (ha i j z).mul (MeromorphicAt.fun_sum fun k _ =>
      (analytic_row hs (hv.analyticAt z) m η Fin.revPerm i j a k).meromorphicAt.mul
        (analytic_row hs (hv.analyticAt z) m η 1 j i k b).meromorphicAt)

private theorem extend_scalar {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] (2:ℂ)] g) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  exact meromorphicOrderAt_eq_top_iff.mp
    ((hf.sub hg).meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ z) (meromorphicOrderAt_eq_top_iff.mpr h))

theorem Weight.action (h : Weight s c) (sol : Bax.Solves e s c (t*Complex.I) L τ q)
    (i : ℤ) (m : ℕ) {A : ℂ → Product.Physical L} (ha : Entries A)
    (hx : ∀ᶠ w in 𝓝[≠] (2:ℂ), op (A w) x =
      Inv.fusedT e s c t L τ 0 (m+1) (2*u (t*Complex.I) i w) • x) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op (factor e s c (t*Complex.I) i w • A w) x =
      F e s c (t*Complex.I) L (Bax.poly s c q e) i (i+↑(m+1)) w • x := by
  let P (w : ℂ) := factor e s c (t*Complex.I) i w • A w
  let d := F e s c (t*Complex.I) L (Bax.poly s c q e) i (i+↑(m+1))
  have hd : Meromorphic d := h.meromorphic_F (h.poly e q) e _ L i _
  have hp : Entries P := ha.scale (h.meromorphic_factor e _ i)
  have hg : ∀ᶠ w in 𝓝[≠] (2:ℂ), op (P w) x = d w • x := by
    filter_upwards [hx,h.shift sol i (m+1) 2] with w hw hw'
    unfold d P
    rw [hw',show op (factor e s c (t*Complex.I) i w • A w) x = factor e s c (t*Complex.I) i w • op (A w) x by
      simp only [op,map_smul,smul_apply],hw,smul_smul]
  have hh (a : Bits L) : ∀ᶠ w in 𝓝[≠] z,
      (op (P w) x).ofLp a = (d w • x).ofLp a := by
    refine extend_scalar (f:=fun w => (op (P w) x).ofLp a) (g:=fun w => (d w • x).ofLp a)
      ?_ (fun y => (hd y).mul (MeromorphicAt.const _ _))
      (hg.mono fun w hw => congrArg (fun v : State L => v.ofLp a) hw) z
    intro y
    change MeromorphicAt (fun w => (P w).mulVec x.ofLp a) y
    simp only [Matrix.mulVec, dotProduct]
    exact MeromorphicAt.fun_sum fun j _ => (hp a j y).mul (MeromorphicAt.const _ _)
  filter_upwards [eventually_all.mpr hh] with w hw
  exact WithLp.ofLp_injective 2 (funext hw)

#print axioms entries_trace
#print axioms entries_open
#print axioms Weight.action
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
