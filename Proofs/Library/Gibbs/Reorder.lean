import AnnalsGibbs.ProductPass
import XXZ.PhaseFourSiteStripProbe

/-! Proposition 3.2. The two homogeneous fused double-row transfer matrices
have arguments v+η and v. The diagonal boundary entries may vary with both
indices. The scalar c contains the remaining boundary normalization.

Reuse XXZ.PhaseFourSiteStripRows, Pass.regroup (from Pass.resolve, the
reflected RLL relation and Exchange.transpose_unit), and
XXZ.PhaseFourSiteStripProbe, Pass.coefficient_continuous. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Complex Finset
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
set_option maxHeartbeats 850000

variable {M N L : ℕ}

abbrev Weight (M : ℕ) := Fin (M+1) → Fin (M+1) → ℂ
abbrev Terms (M N : ℕ) := Fin (M+1) × Fin (M+1) × Fin (N+1) × Fin (N+1) ×
  DoubleIndex M N × DoubleIndex M N

def transfer (L : ℕ) (η w : ℂ) (a : Weight M) : Product.Physical L :=
  ∑ i, ∑ j, a i j • (row M η w Fin.revPerm i j * row M η w 1 j i)

structure Data (M N : ℕ) where
  η : ℂ
  v : ℂ
  g : ℂ
  c : ℂ
  a : Weight M
  b : Weight N

namespace Data
variable {d : Data M N}

def Valid (d : Data M N) : Prop := sinh d.η ≠ 0 ∧ d.η.re = 0 ∧ d.v.re ≠ 0

theorem off (hd : d.Valid) : (d.v+d.η - reflected N d.η d.v).re ≠ 0 := by
  simp [reflected,hd.2.1]
  exact fun e => hd.2.2 (by linarith)

def normalizedProduct (d : Data M N) (L : ℕ) : Product.Physical L :=
  (d.c * ((d.g^L)⁻¹)^2) •
    (transfer L d.η (d.v+d.η) d.a * transfer L d.η d.v d.b)

def pair (d : Data M N) (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex M N) :
    Product.Physical L :=
  ((d.g^L)⁻¹) • (row M d.η (d.v+d.η) σ i.1 j.1 * row N d.η d.v σ i.2 j.2)

def weight (d : Data M N) (t : Terms M N) : ℂ :=
  let (i,j,k,l,q,p) := t
  d.c * d.a i j * d.b k l * coefficient (crossed M N d.η (d.v+d.η) d.v) j l (i,k) q p

def left (d : Data M N) (L : ℕ) (t : Terms M N) : Product.Physical L :=
  let (i,j,_,_,q,p) := t
  d.pair Fin.revPerm (i,q.2) (j,p.2)

def right (d : Data M N) (L : ℕ) (t : Terms M N) : Product.Physical L :=
  let (_,_,k,l,q,p) := t
  d.pair 1 (p.1,l) (q.1,k)

/-- The number of terms and all coefficients are independent of the chain length. -/
theorem reorder (hd : d.Valid) (L : ℕ) :
    d.normalizedProduct L =
      ∑ t, d.weight t • (d.left L t * d.right L t) := by
  rw [normalizedProduct, transfer, transfer]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, regroup L hd.1 hd.2.1 hd.2.2
    (off hd), Finset.smul_sum, smul_smul, Fintype.sum_prod_type, weight, left, right, pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun s _ => ?_
  congr 1
  ring

theorem pair_quotient {e : Data M (M+2)} (hg : e.g = scalar (M+1) e.η e.v)
    (σ : Equiv.Perm (Fin L)) (i j : Product.Index M) :
    e.pair σ i j = Product.entry M e.η e.v σ i j := by
  rw [pair, hg]
  rfl

variable {T : Type} [TopologicalSpace T] {f : T → Data M N}

theorem weight_continuous (hd : ∀ t, (f t).Valid)
    (hη : Continuous fun t => (f t).η) (hv : Continuous fun t => (f t).v)
    (hc : Continuous fun t => (f t).c)
    (ha : ∀ i j, Continuous fun t => (f t).a i j)
    (hb : ∀ i j, Continuous fun t => (f t).b i j)
    (s : Terms M N) : Continuous fun t => (f t).weight s := by
  obtain ⟨i,j,k,l,q,p⟩ := s
  let R := fun t => crossed M N (f t).η ((f t).v+(f t).η) (f t).v
  have hu (t : T) : IsUnit (Exchange.transposeA (R t)) :=
    Exchange.transpose_unit _ _ (hd t).1 (hd t).2.1 (off (hd t))
  have hr : Continuous R := by
    apply Pass.matrix_continuous M N hη
    unfold reflected
    fun_prop
  exact (((hc.mul (ha i j)).mul (hb k l)).mul
    (coefficient_continuous hr hu j l (i,k) q p))

/-- Take T to be the compact set in the strip, with its subtype topology. -/
theorem weight_bound [CompactSpace T] (hd : ∀ t, (f t).Valid)
    (hη : Continuous fun t => (f t).η) (hv : Continuous fun t => (f t).v)
    (hc : Continuous fun t => (f t).c)
    (ha : ∀ i j, Continuous fun t => (f t).a i j)
    (hb : ∀ i j, Continuous fun t => (f t).b i j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖(f t).weight s‖ ≤ C := by
  have h : Continuous fun t => ∑ s, ‖(f t).weight s‖ :=
    continuous_finsetSum _ fun s _ => (weight_continuous hd hη hv hc ha hb s).norm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _, fun t s => ?_⟩
  exact (single_le_sum (f:=fun s => ‖(f t).weight s‖) (fun _ _ => norm_nonneg _)
    (mem_univ s)).trans ((Real.le_norm_self _).trans ((hC t (Set.mem_univ t)).trans
      (le_max_left _ _)))

end Data
#print axioms Data.off
#print axioms Data.reorder
#print axioms Data.pair_quotient
#print axioms Data.weight_continuous
#print axioms Data.weight_bound
end XXZ.AnnalsGibbs.Inversion.Reorder
end
