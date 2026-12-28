import AnnalsGibbs.ReorderControl

/-! Proposition 3.2 at D=s=M+2. For C*/h₀ the two passes both have
auxiliary index M, and each must be divided by sinh(v)^L. The remaining
boundary normalization is included in a. This step uses no dimension
restriction on M beyond M ≥ 0, so it includes s=2. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Real Finset
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 800000

variable {M L : ℕ} {η v : ℂ} {a : Weight M}

def lastPass (M : ℕ) (η v : ℂ) (σ : Equiv.Perm (Fin L)) (i j : Fin (M+1)) :
    Product.Physical L :=
  ((Complex.sinh v)^L)⁻¹ • row M η (v+η) σ i j

def lastMatrix (L : ℕ) (η v : ℂ) (a : Weight M) : Product.Physical L :=
  (((Complex.sinh v)^L)⁻¹)^2 • transfer L η (v+η) a

theorem last_sum (L : ℕ) (η v : ℂ) (a : Weight M) :
    op (lastMatrix L η v a) =
      ∑ t : Fin (M+1) × Fin (M+1),
        (a t.1 t.2 • op (lastPass M η v (Fin.revPerm (n:=L)) t.1 t.2)) *
          op (lastPass M η v (1 : Equiv.Perm (Fin L)) t.2 t.1) := by
  have he : lastMatrix L η v a =
      ∑ t : Fin (M+1) × Fin (M+1), (a t.1 t.2 •
        lastPass M η v (Fin.revPerm (n:=L)) t.1 t.2) * lastPass M η v (1 : Equiv.Perm (Fin L)) t.2 t.1 := by
    simp only [lastMatrix, transfer, lastPass, Fintype.sum_prod_type, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [he]
  simp only [op, map_sum, map_mul, map_smul]

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → State L}
    {X : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {A B C γ : ℝ}

theorem last_control {η v : ℂ → ℂ} {a : ℂ → Weight M}
    (ho : IsOpen U) (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hγ : 0 < γ)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (X L i) U)
    (he : ∀ᶠ L in atTop, ∀ z ∈ U, ∀ i,
      op (lastMatrix L (η z) (v z) (a z)) (x L i) = X L i z • x L i)
    (hw : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ C)
    (hl : ∀ᶠ L in atTop, ∀ z ∈ U, ∀ i j,
      ‖lastPass M (η z) (v z) (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hr : ∀ᶠ L in atTop, ∀ z ∈ U, ∀ i j,
      ∑ k, p L k * ‖op (lastPass M (η z) (v z) 1 i j) (x L k)‖^2 ≤
        (B * (((L:ℝ)+1)*exp (-γ*L)))^2) :
    Control p X U (γ/2) := by
  refine of_expansion (N:=Fintype.card (Fin (M+1) × Fin (M+1))) ho hp hs hx
    (mul_nonneg hc ha) hb hγ hf ?_
  filter_upwards [he,hl,hr] with L he' hl' hr'
  intro z hz
  exact weighted_expansion (last_sum L (η z) (v z) (a z)) (fun t => hw z hz t.1 t.2)
    (fun t => by rw [norm_op]; exact hl' z hz t.1 t.2)
    (fun t => hr' z hz t.2 t.1) (hx L) (he' z hz)

#print axioms last_sum
#print axioms last_control
end XXZ.AnnalsGibbs.Inversion.Reorder
end
