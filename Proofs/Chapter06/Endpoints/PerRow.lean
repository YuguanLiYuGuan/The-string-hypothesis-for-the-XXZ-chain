import AFZBase
import Bridge.AxisSplitFused

/-! On a fixed coordinate disc the scaled local matrices are analytic.
The induction uses the matrix product in the actual order of the sites,
for either direction of a row. The bound is uniform in the spin indices.
For the cardinalities we use Real.add_one_le_exp and Real.exp_nat_mul
from Mathlib/Analysis/Complex/Exponential.lean (v4.36.0, Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Metric Inversion.Reorder AxPass
open Step61.Site.Fusion.Spin.Pass (Bits words)
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {s c : ℂ → ℂ} {E : Set ℝ}

theorem card_bits_exp {L N : ℕ} (h : L ≤ N) :
    (Fintype.card (Bits L) : ℝ) ≤ Real.exp (2*N) := by
  have he : (2:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  rw [show Fintype.card (Bits L) = 2^L by simp [Bits], Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2:ℝ)^L ≤ (Real.exp 2)^L := pow_le_pow_left₀ (by norm_num) he _
    _ ≤ Real.exp (2*N) := by
      rw [← Real.exp_nat_mul, mul_comm, Real.exp_le_exp]
      gcongr

theorem DiscBound.state {L N : ℕ} {C R : ℝ} {T : Bits L → Bits L → ℂ → ℂ} {v : State L}
    (hT : ∀ i j, DiscBound N C R (T i j)) (hL : L ≤ N) (hv : v ≠ 0) :
    ∃ A, DiscBound N (2+C) R A ∧ ∀ z a : ℂ, ∀ M : Product.Physical L,
      (∀ i j, T i j z = M i j) → op M v = a • v → A z = a := by
  have hv' : ∃ i, v.ofLp i ≠ 0 := by
    by_contra! h
    exact hv (WithLp.ofLp_injective 2 (funext h))
  obtain ⟨A,hA,ha⟩ := DiscBound.eigenvalue hT (card_bits_exp hL) hv'
  refine ⟨A,hA,fun z a M he hm => ha z a fun i => ?_⟩
  simp_rw [he]
  exact congrArg (fun w : State L => w.ofLp i) hm

private theorem row_step {n m : ℕ} {C R : ℝ} {f g : Fin (m+1) → ℂ → ℂ}
    (hf : ∀ i, DiscBound n ((m:ℝ)+1+C) R (f i))
    (hg : ∀ i, ∀ z ∈ closedBall (0:ℂ) R, AnalyticAt ℂ (g i) z ∧ ‖g i z‖ ≤ Real.exp C) :
    DiscBound (n+1) ((m:ℝ)+1+C) R (fun z => ∑ i, f i z * g i z) := by
  refine ⟨fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    ((hf i).1 z hz).mul (hg i z hz).1, fun z hz => ?_⟩
  let d := (m:ℝ) + 1
  calc
    _ ≤ ∑ i, ‖f i z * g i z‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m+1), Real.exp ((d+C)*n) * Real.exp C := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul ((hf i).2 z hz) (hg i z hz).2 (norm_nonneg _) (Real.exp_pos _).le
    _ = d * (Real.exp ((d+C)*n) * Real.exp C) := by simp [d,nsmul_eq_mul]
    _ ≤ Real.exp d * (Real.exp ((d+C)*n) * Real.exp C) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp d]) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; unfold d; push_cast; ring_nf

/-- The identity with the normalized row holds at every admissible real x.
Only the bound and analyticity require restriction to the common disc. -/
theorem EndChart.cap_row (Y : EndChart s c E) (m : ℕ) (η a : ℂ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ (L : ℕ) (σ : Equiv.Perm (Fin L)) (i j : Fin (m+1)) (p q : Bits L),
        ∃ f, DiscBound L C R f ∧ ∀ x : ℝ, x ∉ E →
          f (Y.y x) = Y.scale (Y.y x) ^ L * rowF s m η ((x:ℂ)/2+a) σ i j p q := by
  let ι := Step61.Site.Fusion.Spin.State m
  let d := @Step61.Site.Fusion.Spin.depth m
  let B (r : ι × ι) (z : ℂ) :=
    Y.ss (a+((m-d r.1 : ℕ):ℂ)*η) z * (if r.1 = r.2 then 1 else 0) +
    Y.scale z * (s ((d r.1:ℂ)*η) * (if Step61.Site.Fusion.Spin.opposite r.1 = r.2 then 1 else 0))
  have hB (r : ι × ι) : AnalyticAt ℂ (B r) 0 :=
    ((Y.ss_an _).mul analyticAt_const).add (Y.scale_an.mul analyticAt_const)
  have he (i j : Fin (m+1)) (b e : Bool) (x : ℝ) (hx : x ∉ E) :
      B ((i,b),(j,e)) (Y.y x) =
        Y.scale (Y.y x) * blockF s m η ((x:ℂ)/2+a) b e i j := by
    simp only [B,d,blockF,locF,Matrix.of_apply,Y.ss_eq _ _ hx,add_assoc,mul_add,mul_assoc]
  obtain ⟨C,R,hC,hR,h⟩ := common_disc hB
  refine ⟨(m:ℝ)+1+C,R,by positivity,hR,?_⟩
  intro L σ i j p q
  simp only [rowF_entry]
  generalize words σ p = u
  generalize words σ q = v
  clear p q σ
  induction L generalizing i j with
  | zero =>
    refine ⟨fun _ => (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) i j,
      ⟨fun _ _ => analyticAt_const, fun z hz => ?_⟩,fun x hx => ?_⟩
    · simp [Matrix.one_apply]; split <;> simp
    · simp [singleF]
  | succ n ih =>
    obtain ⟨b,u,rfl⟩ := Fin.exists_cons u
    obtain ⟨e,v,rfl⟩ := Fin.exists_cons v
    choose f hf heq using fun k => ih i k u v
    refine ⟨fun z => ∑ k, f k z * B ((k,b),(j,e)) z,
      row_step (g := fun k => B ((k,b),(j,e))) hf (fun k z hz =>
        ⟨(h _ z hz).1,(h _ z hz).2.1⟩),fun x hx => ?_⟩
    rw [singleF_cons, Matrix.mul_apply, pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [heq k x hx,he k j b e x hx]; ring

#print axioms EndChart.cap_row
#print axioms DiscBound.state
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
