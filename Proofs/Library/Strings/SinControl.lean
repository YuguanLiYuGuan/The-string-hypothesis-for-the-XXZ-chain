import StringsIX.SinPass
import AnnalsGibbs.ReorderControl

/-! Real η version of Reorder, ReorderContinuous and ReorderControl.
Reuse the identical Data.normalizedProduct, weights and spectral remainder. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Sine
open Finset Complex
open Step61.Site.Fusion.Spin (reflected)
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 730000

variable {M N L : ℕ} {d : Data M N}
def Good (d : Data M N) : Prop :=
  sinh d.η ≠ 0 ∧ d.η.im = 0 ∧ Real.sin (2*d.v.im) ≠ 0

theorem off (hd : Good d) :
    Real.sin (d.v+d.η - reflected N d.η d.v).im ≠ 0 := by
  simpa [reflected, hd.2.1, two_mul] using hd.2.2



theorem reorder (hd : Good d) (L : ℕ) :
    d.normalizedProduct L =
      ∑ t, d.weight t • (d.left L t * d.right L t) := by
  rw [Data.normalizedProduct, transfer, transfer]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Sine.regroup L hd.1 hd.2.1 (sin_half hd.2.2)
    (off hd), Finset.smul_sum, smul_smul, Fintype.sum_prod_type, Data.weight, Data.left, Data.right, Data.pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun s _ => ?_
  congr 1
  ring

variable {T : Type} [TopologicalSpace T] {f : T → Data M N}

theorem weight_continuous (hd : ∀ t, Good (f t))
    (hη : Continuous fun t => (f t).η) (hv : Continuous fun t => (f t).v)
    (hc : Continuous fun t => (f t).c)
    (ha : ∀ i j, Continuous fun t => (f t).a i j)
    (hb : ∀ i j, Continuous fun t => (f t).b i j)
    (s : Terms M N) : Continuous fun t => (f t).weight s := by
  obtain ⟨i,j,k,l,q,p⟩ := s
  let R := fun t => crossed M N (f t).η ((f t).v+(f t).η) (f t).v
  have hu (t : T) : IsUnit (Spin.Exchange.transposeA (R t)) :=
    trans_unit M N (hd t).1 (hd t).2.1 (off (hd t))
  have hr : Continuous R := by
    apply Spin.Pass.matrix_continuous M N hη
    unfold reflected
    fun_prop
  exact (((hc.mul (ha i j)).mul (hb k l)).mul
    (coefficient_continuous hr hu j l (i,k) q p))

/-- Take T to be the compact set in the strip, with its subtype topology. -/
theorem weight_bound [CompactSpace T] (hd : ∀ t, Good (f t))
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

structure Family (d : T → Data M N) : Prop where
  valid : ∀ t, Good (d t)
  eta : Continuous fun t => (d t).η
  point : Continuous fun t => (d t).v
  scalar : Continuous fun t => (d t).g
  ne : ∀ t, (d t).g ≠ 0
  coeff : Continuous fun t => (d t).c
  first : ∀ i j, Continuous fun t => (d t).a i j
  second : ∀ i j, Continuous fun t => (d t).b i j

section
variable {d : T → Data M N}

theorem Family.bound [CompactSpace T] (h : Family d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖(d t).weight s‖ ≤ C :=
  weight_bound h.valid h.eta h.point h.coeff h.first h.second

theorem Family.apply (h : Family d) (x : State L) :
    Continuous fun t => op ((d t).normalizedProduct L) x := by
  have hg := (h.scalar.pow L).inv₀ (fun t => pow_ne_zero _ (h.ne t))
  have ha := transfer_continuous (a:=fun t => (d t).a) L h.eta (h.point.add h.eta) h.first
  have hb := transfer_continuous (a:=fun t => (d t).b) L h.eta h.point h.second
  have hP : Continuous fun t => (d t).normalizedProduct L :=
    (h.coeff.mul (hg.pow 2)).smul (ha.mul hb)
  have hE : Continuous (fun p : Product.Physical L × State L => op p.1 p.2) := by
    unfold op
    exact Matrix.continuous_uncurry_toEuclideanCLM (n:=Bits L) (𝕜:=ℂ)
  have hC := hE.comp (hP.prodMk (continuous_const (y:=x)))
  simp only [Function.comp_def] at hC
  exact hC

end

theorem operator_sum (hd : Good d) (L : ℕ) :
    op (d.normalizedProduct L) =
      ∑ t, (d.weight t • op (d.left L t)) * op (d.right L t) := by
  rw [reorder hd L]
  simp only [op, map_sum, map_smul, map_mul, smul_mul_assoc]

section
variable {I : Type} [Fintype I] {p : I → ℝ} {f : I → ℂ} {A B C : ℝ}
theorem expansion {x : I → State L} (hd : Good d) (hc : ∀ t, ‖d.weight t‖ ≤ C)
    (hu : ∀ i j, ‖op (d.pair (Fin.revPerm (n:=L)) i j)‖ ≤ A)
    (hw : ∀ i j, ∑ k, p k * ‖op (d.pair 1 i j) (x k)‖ ^ 2 ≤ B^2)
    (hx : ∀ i, ‖x i‖ = 1) (hf : ∀ i, op (d.normalizedProduct L) (x i) = f i • x i) :
    Expansion p x f (Fintype.card (Terms M N)) (C*A) B :=
  weighted_expansion (operator_sum hd L) hc (fun _ => hu _ _) (fun _ => hw _ _) hx hf

end
open Filter
variable [CompactSpace T] {A B γ : ℝ}
variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T}

/-- Here T can be the compact closure of the slightly larger open set U.
The regular spectral parameters need only be dense for each fixed sample. -/
theorem ordinary_control {d : T → Data M (M+2)}
    (hd : Family d) (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hγ : 0 < γ)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)})
    (hl : ∀ᶠ L in atTop, ∀ t i j,
      ‖Product.entry M (d t).η (d t).v (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hw : ∀ᶠ L in atTop, ∀ t i j,
      ∑ k, p L k * ‖op (Product.entry M (d t).η (d t).v 1 i j) (x L k)‖^2 ≤
        (B * (((L:ℝ)+1)*Real.exp (-γ*L)))^2) :
    Control p (fun L i z => P L i z - 1) U (γ/2) := by
  obtain ⟨C,hC,hc⟩ := hd.bound
  refine of_expansion (N:=Fintype.card (Terms M (M+2))) ho hp hs hx
    (mul_nonneg hC ha) hb hγ ?_ ?_
  · filter_upwards [hf] with L hL
    exact fun i => (hL i).sub (differentiableOn_const _)
  filter_upwards [hf,hr,hl,hw] with L hf' hr' hl' hw'
  intro z hz
  let s : U := ⟨z,hz⟩
  refine Sine.expansion (hd.valid (u s)) (hc (u s)) ?_ ?_ (hx L) ?_
  · intro i j
    rw [norm_op, Data.pair_quotient (hg (u s))]
    exact hl' (u s) i j
  · intro i j
    rw [Data.pair_quotient (hg (u s))]
    exact hw' (u s) i j
  · intro i
    have hc' := (hd.apply (x L i)).comp hu
    simp only [Function.comp_def] at hc'
    exact Data.remainder_dense (e:=fun z => d (u z)) (P:=U.domRestrict (P L i))
      (hr' i) hc' (hf' i).continuousOn.domRestrict s

#print axioms reorder
#print axioms Family.bound
#print axioms ordinary_control
end XXZ.AnnalsGibbs.Inversion.Reorder.Sine
end
