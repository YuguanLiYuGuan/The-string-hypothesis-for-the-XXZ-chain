import XXZ.PhaseFourSiteBaxter
import XXZ.PhaseFourSiteCoefficients
import XXZ.PhaseThreeJetGlue

/-! Step 61 resolve §4. From the same homogeneous transfer eigenline
recover the companion to the monic Q. Analytic continuation of the
original coefficient identities gives the unscaled equation away
from the centre. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian Fixed.Comparison

variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}

def pivot (j : Fin n) (z : ℂ) :=
  ((exp z ^ (n-j.val))⁻¹ - exp z ^ (n-j.val)) / (exp z - (exp z)⁻¹)

theorem pivot_inv (j : Fin n) : Meromorphic (fun z => (pivot j z)⁻¹) := by
  have h : Meromorphic exp := fun z => (show AnalyticAt ℂ exp z by fun_prop).meromorphicAt
  have hp : Meromorphic (fun z => exp z ^ (n-j.val)) := h.pow
  exact ((hp.inv.sub hp).div (h.sub h.inv)).inv

theorem t_coeff_real (j : Fin n) (p : Line n) :
    (pivot j p.η)⁻¹ * (((X:ℂ[X])^(2*n)).coeff (n+j.val)
      - (site n (cosh p.η) (above j p.w)).coeff (n+j.val)) = p.w (.inr j) := by
  have hh := reduce_trunc (cosh p.η) n (remainderT j p.w) j (remainderT_high j p.w)
  rw [remainderT_at] at hh
  have he := divided_pivot j p.pos _ _ _ hh (reduce_head _ n 1 (p.w ∘ Sum.inl))
  have hp : pivot j p.η = (fcTPivot (Real.exp p.η) j : ℂ) := by simp [pivot,fcTPivot]
  rw [←p.site_eq,←coeff_sub,site_sub_above,he,hp]
  exact inv_mul_cancel_left₀ (ofReal_ne_zero.mpr
    (fcTPivot_ne (Real.one_lt_exp_iff.mpr p.pos) j)) _

theorem Eigenline.t_coeff (h : Eigenline n α v) (j : Fin n) :
    ∃ a, Related α v (fun p => p.w (.inr j)) a := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hu : ∀ k, ∃ a, Related α v (fun p => above j p.w k) a := by
      rintro (k|k)
      · exact h.q_coeff k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk] using ih k hk
      · simp only [above,Sum.elim_inr,ite_eq_right hk]
        exact ⟨_,Related.const _⟩
    choose a ha using hu
    have he := Related.site_coeff (b:=fun p => above j p.w) (c:=fun z k => a k z) ha (n+j.val)
    have hb := (Related.scalar v α (pivot_inv j)).mul
      ((Related.const (((X:ℂ[X])^(2*n)).coeff (n+j.val))).sub he)
    simp only [t_coeff_real] at hb
    exact ⟨_,hb⟩

def Coordinates (α : ℂ) (v : ℂ → Word n → ℂ) (w : ℂ → Index n → ℂ) :=
  ∀ j, Related α v (fun p => p.w j) (fun z => w z j)

theorem Eigenline.coefficients (h : Eigenline n α v) : ∃ w, Coordinates α v w := by
  have he : ∀ j, ∃ a, Related α v (fun p => p.w j) a := by
    rintro (j|j)
    · exact h.q_coeff j
    · exact h.t_coeff j
  choose a ha using he
  exact ⟨fun z j => a j z,ha⟩

variable {w : ℂ → Index n → ℂ}
theorem Coordinates.site_eq (hw : Coordinates α v w) (h : Eigenline n α v) :
    ∀ᶠ z in 𝓝[≠] α, site n (cosh z) (w z) = X^(2*n) := by
  have hc (j : Fin (n+n+1)) : ∀ᶠ z in 𝓝[≠] α,
      (site n (cosh z) (w z)).coeff j.val = ((X:ℂ[X])^(2*n)).coeff j.val :=
    (Related.site_coeff (b:=fun p => p.w) (c:=w) hw j.val).eq
      (Related.const _) h.nonzero (fun p => by rw [p.site_eq])
  filter_upwards [eventually_all.mpr hc] with z hz
  ext i
  by_cases hi : i < n+n+1
  · exact hz ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt ((site_leading n _ _).2.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (show ((X:ℂ[X])^(2*n)).natDegree < i by
      rw [natDegree_X_pow];omega)]

open Step60.Fusion Orbit

theorem of_site {z : ℂ} (hz : sinh z ≠ 0) (x : Index n → ℂ)
    (hx : site n (cosh z) x = X^(2*n)) (m : ℕ) :
    Equation n m 0 z 1 (X^(2*n)) (Q n x) (FcWronskian.T n x) := by
  obtain ⟨hm,hd⟩ := Q_leading n x
  refine ⟨hm,hd,?_,input_top n 0 _,fun _ => rfl,by omega,?_⟩
  · simp only [mul_zero,zero_mul,add_zero]
    exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => input_high n 0 _ i hi)
  rw [map_one,one_mul,←hx]
  apply positive_ext
  intro u hu
  have hs : s (u+z/2) - s (u-z/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hz
  rw [site_eval_rapidity _ _ _ _ (sub_ne_zero.mp hs),eval_add,
    Limit.prod_eval (argSum_eval u z) (argProd_eval u z) _ hd]
  congr 1
  rw [←mul_div_assoc,←W_eval,mul_div_cancel_left₀ _ hs]

end XXZ.Step61.Site

