import XXZ.Paper93BICommon

/-! The last two bounds of 3.7 follow from coprimality on the common
coefficient ball. The polynomial radius for the actual f is independent
of the ball hypothesis. -/
noncomputable section
open Polynomial Finset Lagrange Real
namespace XXZ.Paper93B.Centre
open Step65.Orbits.Annulus
variable {k n c : ℕ} {a : ℝ} {f : ℂ[X]}

def GoodBall (k : ℕ) (f : ℂ[X]) (r : ℝ) :=
  ∀ u : ℂ[X], u.degree < 2*k → euclidean u < r →
    ∀ v : polynomialFibre k (f-u), IsCoprime v.val.1 v.val.2

theorem all_simple (hf : f.IsMonicOfDegree (2*k)) {r : ℝ} (hb : GoodBall k f r)
    {u : ℂ[X]} (hu : u.degree < 2*k) (ht : euclidean u < r)
    (z : ℂ) (hz : (f-u).IsRoot z) : (derivative (f-u)).eval z ≠ 0 := by
  by_cases h : u = 0
  · have hm : (f-u).IsMonicOfDegree (2*k) := by simpa [h] using hf
    exact roots_simple hm (hb u hu ht) z hz
  exact roots_simple (hf.sub ((natDegree_lt_iff_degree_lt h).mpr hu)) (hb u hu ht) z hz

theorem cost_root (hn : 1 ≤ n) {x : ℂ} (hx : ‖x‖ ≤ (2*(n:ℝ))^c) :
    1+‖x‖ ≤ exp (((c:ℝ)+1)*log (2*n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by positivity)]
  have hh : (1:ℝ) ≤ (2*(n:ℝ))^c := one_le_pow₀ (by linarith)
  calc
    _ ≤ (2*(n:ℝ))^c*2 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem derivative_at (hn : 1 ≤ n) (hf : f.IsMonicOfDegree (2*k))
    (hb : GoodBall k f (exp (-(a*n*log (2*n)))))
    {x : ℂ} (hz : f.IsRoot x) (hx : ‖x‖ ≤ (2*(n:ℝ))^c) :
    exp (-((a+(c:ℝ)+1)*n*log (2*n))) ≤ ‖(derivative f).eval x‖ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < k := by
    by_contra! h
    have : f = 1 := isMonicOfDegree_zero_iff.mp (by simpa [Nat.eq_zero_of_le_zero h] using hf)
    simp [this,IsRoot.def] at hz
  have he := GB.derivative_lower (show 2 ≤ 2*k by omega) hz
    (fun _ hu ht => all_simple hf hb hu ht)
  let u := ((c:ℝ)+1)*n*log (2*n)
  have hx' : 1+‖x‖ ≤ exp u := by
    have hlog := log_nonneg (show (1:ℝ) ≤ 2*n by linarith)
    exact (cost_root hn hx).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn') hlog))
  apply le_of_mul_le_mul_right _ (exp_pos u)
  rw [←exp_add,show -((a+(c:ℝ)+1)*n*log (2*n))+u = -(a*n*log (2*n)) by unfold u;ring]
  exact he.trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))

theorem distances_at (hn : 1 ≤ n) (hk : k ≤ n) (hf : f.IsMonicOfDegree (2*k))
    (hb : GoodBall k f (exp (-(a*n*log (2*n)))))
    (hr : ∀ z, f.IsRoot z → ‖z‖ ≤ (2*(n:ℝ))^c) (i : Fin (2*k)) :
    (∑ j ∈ univ.erase i, |log ‖CT.rootList hf i-CT.rootList hf j‖|) ≤
      (a+5*((c:ℝ)+1))*n*log (2*n) := by
  let r := CT.rootList hf
  have he : f = nodal univ r := CT.nodal_rootList hf
  have he' (j) : f.IsRoot (r j) := by
    change f.eval (r j) = 0
    rw [he]
    exact eval_nodal_at_node (mem_univ j)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let L := ((c:ℝ)+1)*log (2*n)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hb' (j) : ‖r j‖ ≤ exp L/2 := by
    have ht : ‖r j‖ ≤ exp L/2 := by
      have hv := hr _ (he' j)
      unfold L
      rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by positivity)]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (2*(n:ℝ))^c by positivity) (sub_nonneg.mpr hn')]
    exact ht
  have hd := derivative_at hn hf hb (he' i) (hr _ (he' i))
  have ht : ((univ.erase i).card:ℝ) ≤ 2*n := by
    exact_mod_cast ((card_le_univ (univ.erase i)).trans (by simp;omega : Fintype.card (Fin (2*k)) ≤ 2*n))
  have hd' : exp (-((a+(c:ℝ)+1)*n*log (2*n))) ≤ ‖(derivative (nodal univ r)).eval (r i)‖ := by
    rw [←he]; exact hd
  refine (GB.log_distances r i hL hb' hd').trans ?_
  calc
    _ ≤ 2*(2*(n:ℝ))*L + (a+(c:ℝ)+1)*n*log (2*n) := by gcongr
    _ = _ := by unfold L;ring

end XXZ.Paper93B.Centre
