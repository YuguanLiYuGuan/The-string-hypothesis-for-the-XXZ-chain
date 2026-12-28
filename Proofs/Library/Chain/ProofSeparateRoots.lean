import ProofSeparateCoefficients
import Mathlib.Algebra.Polynomial.Roots

/-! The variables v_i are those in ABA.periodic and ABA.Open.eigenvalue,
i.e. the centred rapidities minus η/2. Root equality is multiset equality
in the actual periodic or reflected coordinate, not equality of labellings. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Polynomial Complex RegularLimit
open AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 800000

variable {L M : ℕ} {θ : Fin L → ℂ} {η p q z : ℂ}
    {I J : Type} [Fintype I] [Fintype J]

def table (Y : ℂ → ℂ) (v : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map fun i => Y (v i)

def rootPoly (Y : ℂ → ℂ) (v : I → ℂ) : ℂ[X] :=
  ∏ i, (X - C (Y (v i)))

theorem monic (Y : ℂ → ℂ) (v : I → ℂ) : (rootPoly Y v).Monic :=
  monic_prod_X_sub_C _ _

theorem degree (Y : ℂ → ℂ) (v : I → ℂ) :
    (rootPoly Y v).natDegree = Fintype.card I := by simp [rootPoly]

theorem roots (Y : ℂ → ℂ) (v : I → ℂ) : (rootPoly Y v).roots = table Y v := by
  simpa only [table,rootPoly,Finset.prod,Multiset.map_map,Function.comp_def] using
    roots_multiset_prod_X_sub_C (table Y v)

theorem same_table {Y : ℂ → ℂ} {v : I → ℂ} {w : J → ℂ}
    (h : ∃ c : ℂ, rootPoly Y w = C c * rootPoly Y v) : table Y v = table Y w := by
  obtain ⟨c,hc⟩ := h
  have hn : c ≠ 0 := by
    intro he
    exact (monic Y w).ne_zero (by rw [hc,he,map_zero,zero_mul])
  rw [← roots,← roots,hc,roots_C_mul _ hn]

theorem periodic_product (v : I → ℂ) (hI : Fintype.card I = M) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ u : ℂ,
      (∏ i, sinh (u-v i)) = b * wave M perY (rootPoly perY v) u := by
  refine ⟨∏ i, exp (-v i) / 2,Finset.prod_ne_zero_iff.mpr fun _ _ =>
    div_ne_zero (exp_ne_zero _) two_ne_zero,fun u => ?_⟩
  have he (a : ℂ) : sinh (u-a) =
      exp (-a)/2 * (exp (-u) * (perY u - perY a)) := by
    rw [sinh,show -(u-a) = a-u by ring,exp_sub,exp_sub,exp_neg,exp_neg,perY,perY]
    field_simp
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hI,
    wave,rootPoly,eval_prod,eval_sub,eval_X,eval_C]

theorem open_product (v : I → ℂ) (η u : ℂ) :
    Open.poly η v Finset.univ u = wave 0 (opY η) (rootPoly (opY η) v) u := by
  classical
  rw [Open.pair_eq]
  simp only [wave,pow_zero,one_mul,rootPoly,eval_prod,eval_sub,eval_X,eval_C,opY]

theorem periodic_solve (v : I → ℂ) (hI : Fintype.card I = M) {f : ℂ → ℂ}
    (h : Solves η (perA θ η) (perD θ z) f (fun u => ∏ i, sinh (u-v i))) :
    Solves η (perA θ η) (perD θ z) f (wave M perY (rootPoly perY v)) := by
  obtain ⟨b,hb,he⟩ := periodic_product v hI
  intro u
  have hv := h u
  simp only [he] at hv
  apply mul_left_cancel₀ hb
  linear_combination hv

theorem per_table (hM : M ≤ L) (hg : PerGood L M η z)
    {v : I → ℂ} {w : J → ℂ} (hI : Fintype.card I = M) (hJ : Fintype.card J = M)
    {f : ℂ → ℂ}
    (h₁ : Solves η (perA θ η) (perD θ z) f (fun u => ∏ i, sinh (u-v i)))
    (h₂ : Solves η (perA θ η) (perD θ z) f (fun u => ∏ j, sinh (u-w j))) :
    table perY v = table perY w := by
  exact same_table (per_unique hM hg (monic perY v).ne_zero ((degree perY v).trans hI)
    ((degree perY w).trans hJ).le (periodic_solve _ hI h₁) (periodic_solve _ hJ h₂))

theorem op_table (hM : M ≤ L) (hg : OpGood L M η p q)
    {v : I → ℂ} {w : J → ℂ} (hI : Fintype.card I = M) (hJ : Fintype.card J = M)
    {f : ℂ → ℂ}
    (h₁ : Solves η (opA θ η p q) (opD θ η p q) f (Open.poly η v Finset.univ))
    (h₂ : Solves η (opA θ η p q) (opD θ η p q) f (Open.poly η w Finset.univ)) :
    table (opY η) v = table (opY η) w := by
  refine same_table (op_unique (θ := θ) (f := f) hM hg (monic (opY η) v).ne_zero
    ((degree _ v).trans hI) ((degree _ w).trans hJ).le ?_ ?_)
  · simpa only [Solves,open_product] using h₁
  · simpa only [Solves,open_product] using h₂

#print axioms per_table
#print axioms op_table
end XXZ.Annals55.Separate

