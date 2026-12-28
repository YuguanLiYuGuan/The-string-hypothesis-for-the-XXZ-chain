import StringsIX.PerBasis

/-! In the sine strip the two factors contribute the same sign as
the denominator. Thus the full normalized matrix, including its twist,
has exactly the quotient trace already estimated in Lemma 3.1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open Product.Sine Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {α φ : ℝ} {M : ℕ} {ζ : ℂ}

def domain (α : ℝ) := {ζ : ℂ | Real.sin (ζ.re/2) ≠ 0 ∧ |ζ.im| < α}

theorem domain_open (α : ℝ) : IsOpen (domain α) := by
  have hc : Continuous (fun z : ℂ => Real.sin (z.re/2)) := by fun_prop
  exact (isOpen_ne_fun hc continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem start_re (M : ℕ) (α : ℝ) (ζ : ℂ) : (start M α ζ).re = ζ.re/2 := by
  simp [start,anisotropy]

theorem start_eq (M : ℕ) (α : ℝ) (ζ : ℂ) :
    start M α ζ = pt (M+1) α ζ.re ζ.im * I := by
  rw [← trigPoint_eq,start,trigPoint,Complex.re_add_im,anisotropy]
  push_cast
  ring

def remainder (M : ℕ) (α : ℝ) (L : ℕ) (ζ : ℂ) (i : Coord (M+1)) :=
  Product.ScalarQuotient.entry (M+1) α (pt (M+1) α ζ.re ζ.im) (1 : Equiv.Perm (Fin L)) i i

theorem trace_error (hζ : ζ ∈ domain α) (M L : ℕ) (φ : ℝ) :
    pMatrix L (M+1) (anisotropy α) (start M α ζ) φ - 1 =
      ∑ i : Coord (M+1), coeff φ (M+1) i • remainder M α L ζ i := by
  have ha := (abs_nonneg _).trans_lt hζ.2
  have hp : Product.ScalarQuotient.Interior (M+1) α := fun j hj hk =>
    reg (M+1) ha j hj (by omega)
  rw [start_eq,anisotropy,pMatrix_mul_I]
  exact Twisted.trace_error hp ((pt_shifts (M+1) α ζ.im hζ.1).scalar_ne (M+1)) φ L

/-- Uniform also in the twist, the chain length and continuous compact
families of admissible anisotropies and spectral arguments. -/
theorem operator_bound {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {a : Y → ℝ} {z : Y → ℂ} (ha : Continuous a) (hz : Continuous z)
    (h : ∀ t, z t ∈ domain (a t)) (M : ℕ) :
    ∃ C : ℝ, ∀ t L φ,
      ‖pMatrix L (M+1) (anisotropy (a t)) (start M (a t) (z t)) φ‖ ≤ C := by
  obtain ⟨B,_,hb⟩ := Product.Sine.compact_operator (M:=M) ha (Complex.continuous_re.comp hz)
    (Complex.continuous_im.comp hz) (fun t => (h t).2) (fun t => (h t).1)
  refine ⟨Fintype.card (Coord (M+1)) * B + 1, fun t L φ => ?_⟩
  rw [← sub_add_cancel (pMatrix _ _ _ _ _) 1,trace_error (h t)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq (by simp))
  intro i _
  rw [norm_smul,norm_coeff,one_mul]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb t L 1 0 0 0 0 i i)

variable {m : ℕ → ℕ} {B : Ends.Bases m} {τ : Ends.Values m} {W : Set ℂ}

/-- Apply the conditional one-pass estimate in the actual variable ζ. -/
theorem probability (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hB : Realization α φ B τ) (hw : IsCompact W) (hs : W ⊆ domain α) (M : ℕ) :
    ∃ γ : ℝ, Control (prob α φ coupling B)
      (fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1) (interior W) γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  have he := (eventually_ge_atTop (2:ℕ)).mono (fun L hL => hB.2.1 L hL)
  have hv (ζ : ℂ) (hζ : ζ ∈ interior W) : Real.sin (start M α ζ).re ≠ 0 := by
    rw [start_re]
    exact (hs (interior_subset hζ)).1
  refine one_pass (B:=B) (V:=remainder M α) (E:=fun L i => energy α φ (liftVector (B L i)))
    (f:=fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1)
    coupling hint he isOpen_interior (norm_coeff φ (M+1)) ?_ ?_ ?_
  · refine Eventually.of_forall fun L i => ?_
    have hp := P_holomorphic α φ (U:={v : ℂ | Real.sin v.re ≠ 0}) (fun _ h => h)
      (hB.1 L i).2.1 L (M+2)
    have hc : Differentiable ℂ (start M α) := by unfold start; fun_prop
    exact (hp.comp hc.differentiableOn (fun _ hζ => hv _ hζ)).sub (differentiableOn_const _)
  · refine Eventually.of_forall fun L ζ hζ i => ?_
    have hp := hB.2.2 L i _ (hv ζ hζ) (M+1)
    rw [← trace_error (hs (interior_subset hζ))]
    symm
    apply diag_eigen (lift_unit (B L) i)
    unfold op at hp
    rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,hp,sub_smul,one_smul]
  intro Z C hρ
  have hz : Continuous (fun s : W => s.val) := continuous_subtype_val
  obtain ⟨A,γ,hA,hγ,hd⟩ := Product.Sine.compact_decay (M:=M) (continuous_const (y:=α))
    (Complex.continuous_re.comp hz) (Complex.continuous_im.comp hz)
    (fun s => (hs s.property).2) (fun s => (hs s.property).1) hρ
  refine ⟨A,γ,hA,hγ,?_⟩
  intro ζ hζ t L i
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (hd ⟨ζ,interior_subset hζ⟩ t L false i i)

/-! Proposition 3.2 for Δ = cosh α > 1 with a diagonal twist.
The same sector basis works for all the parameters below the
existential quantifier. See Trig.sums for the original finite sums. -/

theorem on_compact_for_basis (hB : Realization α φ B τ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (J h β : ℝ) (M : ℕ) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ domain α) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain α ∧
      (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) (start M α ζ) θ‖ ≤ C) ∧
      ∃ γ : ℝ, Control (probabilityH α φ J h β B)
        (fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1) V γ := by
  obtain ⟨W,hw,hk',hs'⟩ := exists_compact_between hk (domain_open α) hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  have hz : Continuous (fun z : W => z.val) := continuous_subtype_val
  obtain ⟨C,hC⟩ := operator_bound (continuous_const (y:=α)) hz (fun s => hs' s.property) M
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',
    ⟨C,fun ζ hζ => hC ⟨ζ,interior_subset hζ⟩⟩,?_⟩
  rw [probabilityH_eq]
  exact probability (-J*β/2) hm hint hB hw hs' M

theorem all_strips (ha : 0 < α) (φ : ℝ) (m : ℕ → ℕ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ ∧
      ∀ (J h β : ℝ), J ≠ 0 →
        (∀ L, 2 ≤ L → ∀ i,
          hamiltonian J h 0 0 (Real.cosh α) φ true L *ᵥ (liftVector (B L i)).ofLp =
            (physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (K : Set ℂ), IsCompact K → K ⊆ domain α →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ domain α ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) (start M α ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (probabilityH α φ J h β B)
          (fun L i ζ => P α φ L (M+2) (τ L i) (start M α ζ) - 1) V γ := by
  obtain ⟨B,τ,hB⟩ := realization ha φ m
  exact ⟨B,τ,hB,fun J h β hJ => ⟨physical_action hB hJ h,
    fun M _ hk hs => on_compact_for_basis hB hm hint J h β M hk hs⟩⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.start_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.trace_error
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.operator_bound
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.probability
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.on_compact_for_basis
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.all_strips
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
end
