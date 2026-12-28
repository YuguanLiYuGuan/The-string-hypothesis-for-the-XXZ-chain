import StringsIX.RatTrace
import StringsIX.RatBasis

/-! Twisted periodic inversion with linear weights. The probability
uses the physical Hamiltonian and the same sector basis at every level.
Use the rational decay estimate directly, with no limiting argument
for its constants. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open WithLp
variable {φ : ℝ} {m : ℕ → ℕ} {M L : ℕ} {v : ℂ} {x : State L}
  {U W K : Set ℂ} {B : Ends.Bases m} {τ : Ends.Values m}

theorem normalized (φ : ℝ) (L n : ℕ) (v : ℂ) :
    pMatrix L n v φ =
      (edge φ L v 0 * edge φ L v (n+1))⁻¹ •
        (fused φ L v 1 n * fused φ L v 0 n) := by
  rw [pMatrix,fused,fused,Ends.u_succ,Ends.u_zero,eta,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,smul_smul]
  simp only [Nat.one_add,Nat.zero_add,edge,Ends.u_zero,pow_zero,inv_one,one_mul,
    Product.Rational.scalar,Product.Rational.S,mul_pow]
  congr 1
  have hn := pow_ne_zero (n+1) (twist_ne φ)
  simp only [Ends.u,eta,mul_inv,inv_inv]
  field_simp

theorem p_eigen {f : ℂ → ℂ} (hv : v.re ≠ 0) (hx : Eigen φ x f) (n : ℕ) :
    op (pMatrix L n v φ) x = P φ L (n+1) f v • x := by
  have ha := fused_eigen hv hx 1 n
  have hb := fused_eigen hv hx 0 n
  unfold op at ha hb
  rw [normalized,op,map_smul,map_mul,smul_apply,mul_apply_eq_comp,hb,map_smul,
    ha,smul_smul,smul_smul,P,div_eq_inv_mul,mul_assoc]

/-- The rational Baxter polynomial in Lemma 2.1 gives the two finite
sums on a dense subset. P is holomorphic at all omitted samples. -/
theorem sums (hB : Lines φ B τ) (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (L : ℕ) (i : Sector L (m L)) (M : ℕ) :
    let E := Q.periodic L (m L) id (fun _ => 1) (τ L i) I (Q.twist φ)
    ∃ c, c ≠ 0 ∧ c ∈ closure (Limit.products (m L) 0) ∧ E.RealSolution c ∧ Dense {v : U |
      let f := (grid 1).sample (E.eval c) v
      let h := edge φ L v
      (∀ j ≤ M+3, f j ≠ 0) ∧
      P φ L (M+2) (τ L i) v = Inversion.normalized f h (M+2) ∧
      op (pMatrix L (M+1) v φ) (liftVector (B L i)) =
        Inversion.normalized f h (M+2) • liftVector (B L i)} := by
  obtain ⟨c,hc,hcl,hq⟩ := (hB L i).2.2
  refine ⟨c,hc,hcl,hq,(dense_samples ho (M+2) hq).mono ?_⟩
  intro v hn
  have hr := hv v v.property
  have he := spec_eq hr hq.2.1 hn
  have hp : P φ L (M+2) (τ L i) v =
      Inversion.normalized ((grid 1).sample
        ((Q.periodic L (m L) id (fun _ => 1) (τ L i) I (Q.twist φ)).eval c) v)
        (edge φ L v) (M+2) := by
    rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  exact ⟨hn,hp,by rw [p_eigen hr (hB L i).1,hp]⟩

def domain := {ζ : ℂ | ζ.re ≠ 0 ∧ |ζ.im| < 1}

def start (M : ℕ) (ζ : ℂ) := (ζ - (M+2:ℂ)*I)/2

theorem start_pt (M : ℕ) (ζ : ℂ) :
    start M ζ = Product.Rational.pt (M+1) ζ.re ζ.im := by
  simp only [start,Product.Rational.pt,re_add_im,Nat.cast_add,Nat.cast_one]
  ring

theorem start_re (M : ℕ) {ζ : ℂ} (h : ζ.re ≠ 0) : (start M ζ).re ≠ 0 := by
  simp [start,h]

theorem domain_open : IsOpen domain :=
  (isOpen_ne_fun Complex.continuous_re continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

/-- Open neighbourhoods with compact closure in the strip suffice both
for the absolute mean and for uniformity in conditional probability. -/
theorem probability (hB : Lines φ B τ) (M : ℕ) (coupling : ℝ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hw : IsCompact W) (hs : W ⊆ domain) :
    ∃ γ : ℝ, Control (prob 0 φ coupling B)
      (fun L i ζ => P φ L (M+2) (τ L i) (start M ζ) - 1) (interior W) γ := by
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  let V := fun L ζ i => Product.Rational.entry (M+1) I (start M ζ) (1 : Equiv.Perm (Fin L)) i i
  have hr (ζ : ℂ) (hz : ζ ∈ interior W) :=
    start_re M (hs (interior_subset hz)).1
  refine one_pass (B:=B) (V:=V)
    (f:=fun L i ζ => P φ L (M+2) (τ L i) (start M ζ) - 1)
    coupling hint (energy_on_basis hB) isOpen_interior (norm_coeff φ (M+1)) ?_ ?_ ?_
  · refine Eventually.of_forall fun L i ζ hz => ?_
    have ha : AnalyticAt ℂ (start M) ζ := by unfold start; fun_prop
    exact (((P_analytic φ (hr ζ hz) (hB L i).2.1 L (M+2)).comp ha).sub
      analyticAt_const).differentiableAt.differentiableWithinAt
  · refine Eventually.of_forall fun L ζ hz i => ?_
    have he := p_eigen (hr ζ hz) (hB L i).1 (M+1)
    dsimp only [V]
    rw [← trace_error _ (hr ζ hz)]
    symm
    apply diag_eigen (lift_unit (B L) i)
    unfold op at he
    rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,he,sub_smul,one_smul]
  intro Z C hρ
  have hx : Continuous fun t : W => t.val.re := by fun_prop
  have hy : Continuous fun t : W => t.val.im := by fun_prop
  obtain ⟨A,γ,hA,hγ,hd⟩ := Product.Rational.compact_decay (M:=M) hx hy
    (fun t => (hs t.property).2) (fun t => (hs t.property).1) hρ
  refine ⟨A,γ,hA,hγ,?_⟩
  intro ζ hz t L i
  dsimp only [V]
  rw [start_pt]
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (hd ⟨ζ,interior_subset hz⟩ t L false i i)

theorem on_compact_for_basis (hB : Lines φ B τ) (J h β : ℝ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (M : ℕ) (hk : IsCompact K) (hs : K ⊆ domain) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (start M ζ) θ‖ ≤ C) ∧
      ∃ γ : ℝ, Control (probabilityH 0 φ J h β B)
        (fun L i ζ => P φ L (M+2) (τ L i) (start M ζ) - 1) V γ := by
  obtain ⟨W,hw,hk',hs'⟩ := exists_compact_between hk domain_open hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  have hx : Continuous fun t : W => t.val.re := by fun_prop
  have hy : Continuous fun t : W => t.val.im := by fun_prop
  obtain ⟨C,hC⟩ := operator_bound (M:=M) hx hy
    (fun t => (hs' t.property).2) (fun t => (hs' t.property).1)
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,?_⟩
  · intro ζ hz
    rw [start_pt]
    exact hC ⟨ζ,interior_subset hz⟩
  rw [probabilityH_eq]
  exact probability hB M _ hm hint hw hs'

theorem all_strips (φ : ℝ) (m : ℕ → ℕ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Lines φ B τ ∧
      (∀ L i, ∀ v : ℂ, v.re ≠ 0 → ∀ n,
        op (pMatrix L n v φ) (liftVector (B L i)) =
          P φ L (n+1) (τ L i) v • liftVector (B L i)) ∧
      ∀ (J h β : ℝ), J ≠ 0 →
        (∀ᶠ L in atTop, ∀ i,
          hamiltonian J h 0 0 1 φ true L *ᵥ (liftVector (B L i)).ofLp =
            (physicalEnergy 0 φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (K : Set ℂ), IsCompact K → K ⊆ domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (start M ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (probabilityH 0 φ J h β B)
          (fun L i ζ => P φ L (M+2) (τ L i) (start M ζ) - 1) V γ := by
  obtain ⟨B,τ,hB⟩ := lines φ m
  exact ⟨B,τ,hB,fun L i _ hv => p_eigen hv (hB L i).1,
    fun J h β hJ => ⟨physical_action hB hJ h,
      fun M _ hk hs => on_compact_for_basis hB J h β hm hint M hk hs⟩⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.normalized
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.p_eigen
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.probability
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.on_compact_for_basis
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.all_strips
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
