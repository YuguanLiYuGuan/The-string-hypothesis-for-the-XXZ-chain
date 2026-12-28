import AnnalsGibbs.ReorderLast

/-! Proposition 3.2, final level. Fix r and ω before extending the
scalar identity from regular points. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 850000
variable {M L : ℕ}

namespace Data

def Cycle (d : Data M M) (x : State L) (P X ω r : ℂ) : Prop :=
  ∃ q h : ℕ → ℂ, (∀ j ≤ M+2, q j ≠ 0) ∧ h 0 ≠ 0 ∧ h (M+1) ≠ 0 ∧
    h 0 * h (M+1) = d.c⁻¹ * (d.g^L)^2 ∧
    op (transfer L d.η (d.v+d.η) d.a) x = F q h 1 (M+2) • x ∧
    op (transfer L d.η d.v d.b) x = F q h 0 (M+1) • x ∧
    P = normalized q h (M+1) ∧ X = F q h 1 (M+1) / h 0 ∧
    q (M+1) = ω * q 0 ∧ q (M+2) = ω * q 1 ∧ r = h 0 / h (M+1)

theorem cycle_point {d : Data M M} {x : State L} {P X ω r : ℂ} (ho : ω^2 = 1)
    (h : d.Cycle x P X ω r) :
    op (d.normalizedProduct L) x = P • x ∧ P = (1+ω*X)*(1+r*(ω*X)) := by
  obtain ⟨q,h,hq,h₀,h₁,hr,ha,hb,rfl,rfl,hs,ht,rfl⟩ := h
  refine ⟨p_eigen hr ha hb, ?_⟩
  rw [cycle (Nat.succ_pos M) ho h₀ h₁ (hq 0 (by omega)) (hq 1 (by omega)) hs ht]
  have he : h 0 / h (M+1) * (ω * (F q h 1 (M+1) / h 0)) =
      ω * (F q h 1 (M+1) / h (M+1)) := by field_simp
  rw [he]

theorem cycle_dense {T : Type} [TopologicalSpace T] {d : T → Data M M}
    {x : State L} {P X r : T → ℂ} {ω : ℂ}
    (ho : ω^2 = 1) (hd : Dense {z | (d z).Cycle x (P z) (X z) ω (r z)})
    (hc : Continuous fun z => op ((d z).normalizedProduct L) x)
    (hp : Continuous P) (hx : Continuous X) (hr : Continuous r) (z : T) :
    op ((d z).normalizedProduct L) x = P z • x ∧
      P z = (1+ω*X z)*(1+r z*(ω*X z)) := by
  let S := {z | (d z).Cycle x (P z) (X z) ω (r z)}
  have he : Set.EqOn (fun z => op ((d z).normalizedProduct L) x) (fun z => P z • x) S :=
    fun _ hz => (cycle_point ho hz).1
  have hf : Set.EqOn P (fun z => (1+ω*X z)*(1+r z*(ω*X z))) S :=
    fun _ hz => (cycle_point ho hz).2
  exact ⟨he.closure hc (hp.smul continuous_const) (hd z),
    hf.closure hp (by fun_prop) (hd z)⟩

end Data

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {d : T → Data M M}
    {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → State L}
    {X P : ∀ L, I L → ℂ → ℂ} {ω : ∀ L, I L → ℂ}
    {U : Set ℂ} {u : U → T} {r : U → ℂ} {A B R γ : ℝ}

theorem cycle_control (hd : Data.Family d)
    (hl : ∀ t L i j, ‖(d t).pair (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hb : ∀ t L i j, ‖(d t).pair (1 : Equiv.Perm (Fin L)) i j‖ ≤ B)
    (ho : IsOpen U) (hu : Continuous u) (hr : Continuous r) (hR : ∀ z, ‖r z‖ ≤ R)
    (hp : ∀ L i, 0 ≤ p L i) (hx : ∀ L i, ‖x L i‖ = 1)
    (hω : ∀ L i, ω L i ^ 2 = 1) (hX : Control p X U γ)
    (hc : ∀ᶠ L in atTop, ∀ i, ContinuousOn (X L i) U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (he : ∀ᶠ L in atTop, ∀ i, Dense {z : U |
      (d (u z)).Cycle (x L i) (P L i z) (X L i z) (ω L i) (r z)}) :
    Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨K,hK⟩ := uniform_product hd hl hb
  refine last_level (C:=K) (T:=R) ho hp hf hX ?_
  filter_upwards [hc,hf,he] with L hc' hf' he'
  intro z hz i
  let s : U := ⟨z,hz⟩
  have h := (hd.apply (x L i)).comp hu
  simp only [Function.comp_def] at h
  obtain ⟨ha,hs⟩ := Data.cycle_dense (d:=fun z => d (u z))
    (P:=U.domRestrict (P L i)) (X:=U.domRestrict (X L i))
    (hω L i) (he' i) h (hf' i).continuousOn.domRestrict (hc' i).domRestrict hr s
  have hw : ‖ω L i‖ = 1 := by
    rcases sq_eq_one_iff.mp (hω L i) with e|e <;> simp [e]
  exact ⟨eigen_bound (hx L i) ha ((norm_op _).trans_le (hK (u s) L)), ω L i, r s, hw, hR s, hs⟩

#print axioms Data.cycle_point
#print axioms Data.cycle_dense
#print axioms cycle_control
end XXZ.AnnalsGibbs.Inversion.Reorder
end
