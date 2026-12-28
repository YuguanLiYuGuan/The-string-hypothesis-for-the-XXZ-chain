import AnnalsGibbs.ReorderPairCompact

/-! The conditional estimate for ordinary levels uses the comparison of
density matrices before division by the probability q of the sector.
The field z L belongs to the compact set Z throughout. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 850000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {H C K δ : ℝ} {ρ : Z → Product.State}

theorem uniform_U {η v : T → ℂ}
    (hu : ∀ s, ∃ H : ℝ, ∀ᶠ t in 𝓝 s, ∀ L (σ : Equiv.Perm (Fin L)) i j a b,
      ‖Product.U M (η t) (v t) σ i j a b‖ ≤ H) :
    ∃ H : ℝ, 0 < H ∧ ∀ t L (σ : Equiv.Perm (Fin L)) i j a b,
      ‖Product.U M (η t) (v t) σ i j a b‖ ≤ H := by
  let P := fun (t : T) (B _γ : ℝ) => ∀ L (σ : Equiv.Perm (Fin L)) i j a b,
    ‖Product.U M (η t) (v t) σ i j a b‖ ≤ B
  have h (s : T) : ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ := by
    obtain ⟨R,hR⟩ := hu s
    exact ⟨max R 1,1,zero_lt_one.trans_le (le_max_right _ _),one_pos,hR.mono
      fun _ ht L σ i j a b => (ht L σ i j a b).trans (le_max_left _ _)⟩
  obtain ⟨B,_,hB,_,he⟩ := compact_constants (P:=P)
    (fun _ {_ _ _ _} _ hle _ ht L σ i j a b => (ht L σ i j a b).trans hle) h
  exact ⟨B,hB,he⟩

theorem uniform_entry (hd : Data.Family d) (hv : ∀ t, InStrip (d t))
    (hu : ∀ t L (σ : Equiv.Perm (Fin L)) i j a b,
      ‖Product.U M (d t).η (d t).v σ i j a b‖ ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ t L (σ : Equiv.Perm (Fin L)) i j,
      ‖Product.entry M (d t).η (d t).v σ i j‖ ≤ A := by
  let P := fun (t : T) (B _γ : ℝ) => ∀ L (σ : Equiv.Perm (Fin L)) i j,
    ‖Product.entry M (d t).η (d t).v σ i j‖ ≤ B
  have h (s : T) : ∃ B γ, 0 < B ∧ 0 < γ ∧ ∀ᶠ t in 𝓝 s, P t B γ := by
    obtain ⟨R,_,hR⟩ := Product.local_norm_entry_of_U hd.eta
      (fun t => regular_of_strip (hv t)) s
    refine ⟨max (R*H) 1,1,zero_lt_one.trans_le (le_max_right _ _),one_pos,hR.mono ?_⟩
    intro t ht L σ i j
    have hs : S (d t).η (d t).v (M+1) ≠ 0 :=
      sinh_off (by simp [(hd.valid t).2.1,(hd.valid t).2.2])
    exact (ht _ hs L σ H (hu t L σ) i j).trans (le_max_left _ _)
  obtain ⟨B,_,hB,_,he⟩ := compact_constants (P:=P)
    (fun _ {_ _ _ _} _ hle _ ht L σ i j => (ht L σ i j).trans hle) h
  exact ⟨B,hB,he⟩

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z} {q : ℕ → ℝ}

theorem ordinary_of_free (hd : Data.Family d) (hv : ∀ t, InStrip (d t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hU : ∀ t L (σ : Equiv.Perm (Fin L)) i j a b,
      ‖Product.U M (d t).η (d t).v σ i j a b‖ ≤ H)
    (hρ : Free ρ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : ∀ᶠ L in atTop, 0 < q L ∧ δ ≤ q L * Real.sqrt L)
    (hc : ∀ᶠ L in atTop, ((K:ℂ) • (ρ (z L) L * (ρ (z L) L)ᴴ) -
      (q L:ℂ) • density (p L) (x L)).PosSemidef)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)}) :
    ∃ γ : ℝ, Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨A,hA,hl⟩ := uniform_entry hd hv hU
  obtain ⟨B,γ,hB,hγ,hW⟩ := compact_decay hd hv hρ
    (fun t => ⟨H,fun r L => hU t L (Product.order r L)⟩)
  refine ⟨γ/2,ordinary_control (B:=Real.sqrt (K/δ)*B) hd hg ho hu hp hs hx hA.le
    (by positivity) hγ hf hr (Eventually.of_forall fun L t => hl t L Fin.revPerm) ?_⟩
  filter_upwards [hq,hc] with L hq' hc'
  intro t i j
  exact conditional_moment hK hδ hq'.1 hq'.2 hc' (hW t (z L) L i j)

#print axioms uniform_U
#print axioms uniform_entry
#print axioms ordinary_of_free
end XXZ.AnnalsGibbs.Inversion.Reorder
end
