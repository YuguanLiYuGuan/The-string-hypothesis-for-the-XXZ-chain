import AnnalsGibbs.OpBasisResult

/-! Commutation on the common open set follows by testing on every
Bethe vector. Continue each matrix entry, without continuing a basis
or dividing by a spectral factor. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L M : ℕ} {l : List (Fin L)} {η p q : ℂ} {θ : Fin L → ℂ}

theorem joint_of_cleared {w : Sector L M → ℂ} {f : ℂ → ℂ}
    (hw : w ≠ 0) (h : ∀ u, cleared M l η θ p q u *ᵥ w = f u • w) :
    ∃ τ : ℂ → ℂ, Continuous τ ∧ (∀ u, transfer M l η θ p q u *ᵥ w = τ u • w) ∧
      (∀ u, t η u * τ u = f u) := by
  refine eigenvalue_of_product hw (t η) (fun u => transfer M l η θ p q u *ᵥ w) f
    ((continuous_transfer θ p q l η M).matrix_mulVec continuous_const) ?_ ?_
  · intro u
    filter_upwards [avoid2 (u+u+η)] with a ha
    unfold t
    rwa [show u+a+(u+a)+η = u+u+η+(a+a) by ring]
  intro u
  rw [← smul_mulVec]
  exact h u

/-- Move the commutation identity from an open set with a common
basis to every parameter. The entries in each product are analytic. -/
theorem commute_by_continuation {Z J : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [Fintype J] [DecidableEq J] (T : Z → ℂ → Matrix J J ℂ) {x : Z}
    (ha : ∀ z u i j, AnalyticAt ℂ (fun y => T y u i j) z)
    (hb : ∀ᶠ z in 𝓝 x, ∃ B : Module.Basis J ℂ (J → ℂ),
      ∀ i, ∃ τ : ℂ → ℂ, ∀ u, T z u *ᵥ B i = τ u • B i)
    (y : Z) (u v : ℂ) : Commute (T y u) (T y v) := by
  have hc : ∀ᶠ z in 𝓝 x, T z u * T z v = T z v * T z u := by
    filter_upwards [hb] with z hz
    obtain ⟨B,hB⟩ := hz
    apply Matrix.toLin'.injective
    apply B.ext
    intro i
    obtain ⟨τ,he⟩ := hB i
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← mulVec_mulVec,← mulVec_mulVec,
      he,he,mulVec_smul,mulVec_smul,he,he,smul_comm]
  apply Matrix.ext
  intro m n
  have hp (a b : ℂ) :
      AnalyticOnNhd ℂ (fun z => (T z a * T z b) m n) Set.univ := by
    intro z _
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha z a m i).mul (ha z b i n)
  apply congrFun ((hp u v).eq_of_eventuallyEq (hp v u) (z₀ := x) ?_) y
  exact hc.mono fun z hz => congrArg (fun A : Matrix J J ℂ => A m n) hz

theorem transfer_commute (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (p q u v : ℂ) :
    Commute (transfer M l η θ p q u) (transfer M l η θ p q v) := by
  let T := fun (z : Parameters L) => transfer M l z.1 z.2.1 z.2.2.1 z.2.2.2
  obtain ⟨x,hx⟩ := common_open M hl hall
  refine commute_by_continuation T (x:=x) ?_ ?_ (η,θ,p,q) u v
  · intro z a i j
    exact analytic_transfer analyticAt_fst (shifts z) (ratio_plus z) (ratio_minus z) M l a i j
  filter_upwards [hx] with z hz
  obtain ⟨B,hB⟩ := hz
  refine ⟨B,fun i => ?_⟩
  obtain ⟨f,_,hf,_⟩ := hB i
  obtain ⟨τ,_,he,_⟩ := joint_of_cleared (B.ne_zero i) hf
  exact ⟨τ,he⟩

theorem tau_commute (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (p q u v : ℂ) :
    Commute (tau l η θ p q u) (tau l η θ p q v) := by
  apply ABA.test
  intro w s
  let j : Sector L s.card := ⟨s,rfl⟩
  have h (a b : ℂ) :
      ((tau l η θ p q a * tau l η θ p q b) *ᵥ w) s =
        ((transfer s.card l η θ p q a * transfer s.card l η θ p q b) *ᵥ fun i => w i.val) j := by
    rw [← mulVec_mulVec,← mulVec_mulVec,show
      transfer s.card l η θ p q b *ᵥ (fun i => w i.val) =
      (fun i => (tau l η θ p q b *ᵥ w) i.val) from funext (restrict θ p q b l η w),restrict]
  rw [h,h,(transfer_commute s.card hl hall η θ p q u v).eq]

#print axioms joint_of_cleared
#print axioms commute_by_continuation
#print axioms transfer_commute
#print axioms tau_commute
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
