import StringsIX.VarIXResult

/-! An independent route at fixed real parameters. The input is the
finite-interval local indistinguishability estimate of Bluhm, Capel
and Pérez-Hernández (arXiv:2104.04419), applied separately at the two
ends. We prove existence of the bulk expectation and the bound OnePoint.
No joint uniformity in a change of parameters is assumed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}

def window (H : Product.State) (r : Bool) (X : Physical d) (p q : ℕ) :=
  mean (H (p+d+q)) (insertAt r p q X)

/-- Enlarging either end of an interval, keeping an unchanged segment
of at least 2m sites from that end to the insertion. The two tensor
orientations interchange the two ends. -/
def Deletion (H : Product.State) (C γ : ℝ) : Prop :=
  ∀ (r : Bool) (d : ℕ) (X : Physical d), 0 < d → ∀ (p q m : ℕ),
    (2*m ≤ p → ∀ P ≥ p, ‖window H r X p q - window H r X P q‖ ≤
      C * ‖X‖ * Real.exp (-γ*m)) ∧
    (2*m ≤ q → ∀ Q ≥ q, ‖window H r X p q - window H r X p Q‖ ≤
      C * ‖X‖ * Real.exp (-γ*m))

def LocalIndistinguishability : Prop :=
  ∀ H : Product.State, HomogeneousNearestNeighbour H →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ Deletion H C γ

theorem joined_entry (r : Bool) (X : Physical p) (Y : Physical q)
    (a b : Bits p) (x y : Bits q) :
    join r X Y ((pieces r p q).symm (a,x)) ((pieces r p q).symm (b,y)) = X a b * Y x y := by
  change X ((pieces r p q) _).1 ((pieces r p q) _).1 *
    Y ((pieces r p q) _).2 ((pieces r p q) _).2 = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem norm_insert (r : Bool) (p q : ℕ) (X : Physical d) : ‖insertAt r p q X‖ = ‖X‖ := by
  apply NonUnitalStarAlgHom.norm_map (insertHom r p d q) _ X
  intro A B h
  ext i j
  let a : Bits p := fun _ => false
  let b : Bits q := fun _ => false
  let y (x : Bits d) := (pieces r (p+d) q).symm ((pieces r p d).symm (a,x),b)
  have e := congrArg (fun M : Physical (p+d+q) => M (y i) (y j)) h
  change insertAt r p q A (y i) (y j) = insertAt r p q B (y i) (y j) at e
  simpa only [insertAt,y,joined_entry,Matrix.one_apply_eq,mul_one,one_mul] using e

def cost (C γ : ℝ) := 2*C*Real.exp γ

theorem Deletion.compare (h : Deletion H C γ) (hc : 0 ≤ C) (hg : 0 < γ)
    (r : Bool) {X : Physical d} (hd : 0 < d) (hp : m ≤ p) (hq : m ≤ q)
    {N : ℕ} (hpN : p ≤ N) (hqN : q ≤ N) :
    ‖window H r X p q - window H r X N N‖ ≤ cost C γ * ‖X‖ * Real.exp (-(γ/2)*m) := by
  have ha := (h r d X hd p q (m/2)).1 (by omega) N hpN
  have hb := (h r d X hd N q (m/2)).2 (by omega) N hqN
  have ht : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+2 := by exact_mod_cast (show m ≤ 2*(m/2)+2 by omega)
  have he : Real.exp (-γ*((m/2:ℕ):ℝ)) ≤ Real.exp γ * Real.exp (-(γ/2)*m) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left ht hg.le]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (window H r X N q) _).trans
    ((add_le_add ha hb).trans ?_)
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (mul_nonneg hc (norm_nonneg X))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold cost
  ring

theorem Deletion.cauchy (h : Deletion H C γ) (hc : 0 ≤ C) (hg : 0 < γ)
    (r : Bool) (X : Physical d) (hd : 0 < d) :
    CauchySeq (fun N : ℕ => window H r X N N) := by
  refine cauchySeq_of_le_tendsto_0' _ ?_ (exp_decay (cost C γ * ‖X‖) (half_pos hg))
  intro n m hnm
  rw [dist_eq_norm]
  exact h.compare hc hg r hd le_rfl le_rfl hnm hnm

theorem Deletion.bulk (h : Deletion H C γ) (hc : 0 ≤ C) (hg : 0 < γ)
    (r : Bool) (X : Physical d) (hd : 0 < d) :
    ∃ z : ℂ, ∀ p q m : ℕ, m ≤ p → m ≤ q →
      ‖window H r X p q - z‖ ≤ cost C γ * ‖X‖ * Real.exp (-(γ/2)*m) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (h.cauchy hc hg r X hd)
  refine ⟨z,fun p q m hp hq => ?_⟩
  apply le_of_tendsto (hz.const_sub (window H r X p q)).norm
  filter_upwards [eventually_ge_atTop p,eventually_ge_atTop q] with N ha hb
  exact h.compare hc hg r hd hp hq ha hb

theorem placed (H : Product.State) (r : Bool) (X : Physical d) {p q : ℕ}
    (he : p+d+q=n) :
    mean (H n) (he ▸ insertAt r p q X) = window H r X p q ∧
    ‖(he ▸ insertAt r p q X : Physical n)‖ = ‖X‖ := by
  subst n
  exact ⟨rfl,norm_insert r p q X⟩

theorem Deletion.one (h : Deletion H C γ) (hc : 0 ≤ C) (hg : 0 < γ)
    (r : Bool) (X : (k : ℕ) → Physical (k+1)) :
    ∃ z, OnePoint H (translates r X) z (max 1 (cost C γ)) (γ/2) := by
  choose z hz using fun k => h.bulk hc hg r (X k) (Nat.succ_pos k)
  refine ⟨z,?_⟩
  intro n k m i hp hq
  obtain ⟨he,hn⟩ := placed H r (X k) (insert_length r i)
  unfold translates
  rw [he,hn]
  refine (hz k _ _ m (by split <;> omega) (by split <;> omega)).trans ?_
  have hm : cost C γ ≤ (max 1 (cost C γ))^(k+2) := by
    exact (le_max_right 1 _).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 (cost C γ))
        (show 1 ≤ k+2 by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (norm_nonneg _)) (Real.exp_pos _).le

theorem free_one (h : LocalIndistinguishability) (b w Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ (r : Bool) (X : (k : ℕ) → Physical (k+1)),
      ∃ z, OnePoint (freeExponent b w Δ) (translates r X) z C γ := by
  obtain ⟨C,γ,hc,hg,ha⟩ := h _ (free_homogeneous b w Δ)
  exact ⟨_,_,le_max_left 1 (cost C γ),half_pos hg,ha.one hc.le hg⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.joined_entry
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.norm_insert
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Deletion.compare
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Deletion.cauchy
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Deletion.bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.placed
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Deletion.one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.free_one
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
