import AnnalsGibbs.ReorderContinuous
import AnnalsGibbs.ReorderSpectrum

/-! Proposition 3.2 on the ordinary levels D=M+2 of the open chain.
The sample weights and the second moment refer to the same conditional
measure. The quotient estimate and the regular spectral identities are
explicit inputs. The coefficient bound and Expansion are derived here. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Real
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

variable {M N L : ℕ} {T : Type} [TopologicalSpace T] [CompactSpace T]
    {d : T → Data M N} {A B γ : ℝ}

theorem norm_op (X : Product.Physical L) : ‖op X‖ = ‖X‖ :=
  Matrix.l2_opNorm_toEuclideanCLM X

/-- For the product defining p, use M=N=D-1, with the shifted matrix first. -/
theorem uniform_product (hd : Data.Family d)
    (hu : ∀ t L i j, ‖(d t).pair (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hw : ∀ t L i j, ‖(d t).pair (1 : Equiv.Perm (Fin L)) i j‖ ≤ B) :
    ∃ K : ℝ, ∀ t L, ‖(d t).normalizedProduct L‖ ≤ K := by
  obtain ⟨C,_,hc⟩ := hd.bound
  refine ⟨Fintype.card (Terms M N) * ((C*A)*B), fun t L => ?_⟩
  rw [← norm_op]
  exact Data.product_bound (hd.valid t) (hc t)
    (fun i j => by rw [norm_op]; exact hu t L i j)
    (fun i j => by rw [norm_op]; exact hw t L i j)

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T}

/-- Here T can be the compact closure of the slightly larger open set U.
The regular spectral parameters need only be dense for each fixed sample. -/
theorem ordinary_control {d : T → Data M (M+2)}
    (hd : Data.Family d) (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hγ : 0 < γ)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)})
    (hl : ∀ᶠ L in atTop, ∀ t i j,
      ‖Product.entry M (d t).η (d t).v (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hw : ∀ᶠ L in atTop, ∀ t i j,
      ∑ k, p L k * ‖op (Product.entry M (d t).η (d t).v 1 i j) (x L k)‖^2 ≤
        (B * (((L:ℝ)+1)*exp (-γ*L)))^2) :
    Control p (fun L i z => P L i z - 1) U (γ/2) := by
  obtain ⟨C,hC,hc⟩ := hd.bound
  refine of_expansion (N:=Fintype.card (Terms M (M+2))) ho hp hs hx
    (mul_nonneg hC ha) hb hγ ?_ ?_
  · filter_upwards [hf] with L hL
    exact fun i => (hL i).sub (differentiableOn_const _)
  filter_upwards [hf,hr,hl,hw] with L hf' hr' hl' hw'
  intro z hz
  let s : U := ⟨z,hz⟩
  refine Data.expansion (hd.valid (u s)) (hc (u s)) ?_ ?_ (hx L) ?_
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

#print axioms norm_op
#print axioms uniform_product
#print axioms ordinary_control
end XXZ.AnnalsGibbs.Inversion.Reorder
end
