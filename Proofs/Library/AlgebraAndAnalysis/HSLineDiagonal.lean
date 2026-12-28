import XXZ.Paper93BHSLineColumn

/-! Separate one joint eigenvalue at the centre. Its linear combination
remains simple locally. The normalized column determines the full tuple. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS.Line
variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def Joint (U : κ → Matrix ι ι ℂ) (y : κ → ℂ) : Prop :=
  ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ j, U j *ᵥ v = y j • v

omit [DecidableEq ι] [DecidableEq κ] in
theorem separate {x : ι → κ → ℂ} (hx : Function.Injective x)
    (e : Fin (Fintype.card κ) ≃ κ) (i : ι) :
    ∃ c : ℂ, ∀ j, (∑ k : Fin (Fintype.card κ), c^k.val * x j (e k)) = (∑ k : Fin (Fintype.card κ), c^k.val * x i (e k)) → j=i := by
  let S := fun k => Finset.univ.image (fun j => x j (e k))
  obtain ⟨c,hc⟩ := Bethe.exists_separating_linear_combination S (x i ∘ e)
  refine ⟨c,fun j h => hx ?_⟩
  have he := hc (x j ∘ e) (fun k => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) h
  exact funext fun k => by simpa using congrFun he (e.symm k)

omit [DecidableEq κ] in
theorem on_diagonal {Z : E → κ → Matrix ι ι ℂ} {x : ι → κ → ℂ}
    (ha : ∀ j, AnalyticAt ℂ (fun t => Z t j) 0)
    (hc : ∀ᶠ t in 𝓝 (0:E), ∀ j k, Commute (Z t j) (Z t k))
    (hx : Function.Injective x)
    (hd : ∀ j, Z 0 j = diagonal (fun i => x i j)) (i : ι) :
    ∃ χ : E → κ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = x i ∧
      (∀ᶠ t in 𝓝 (0:E), Joint (Z t) (χ t)) ∧
      (∀ᶠ p in 𝓝 ((0:E),x i), Joint (Z p.1) p.2 → χ p.1 = p.2) := by
  let e := (Fintype.equivFin κ).symm
  obtain ⟨c,hc₀⟩ := separate hx e i
  let tag (y : κ → ℂ) := ∑ k : Fin (Fintype.card κ), c^k.val * y (e k)
  let A (t : E) := ∑ k : Fin (Fintype.card κ), c^k.val • Z t (e k)
  let d := fun j => tag (x j)
  have hs : ∀ j, d j = d i → j=i := hc₀
  have hA : AnalyticAt ℂ A 0 := Finset.univ.analyticAt_fun_sum fun k _ =>
    (show AnalyticAt ℂ (fun _ : E => c^k.val) 0 from analyticAt_const).smul (ha (e k))
  have h₀ : A 0 = diagonal d := by
    ext a b
    by_cases h : a=b
    · subst b
      simp only [A,Matrix.sum_apply,hd,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul]
      rfl
    simp [A,hd,Matrix.sum_apply,h]
  obtain ⟨f,hf,hf₀,hr,hu⟩ := root hA h₀ hs
  have hbase : IsUnit (aux (A 0) (f 0) i).det := by
    rw [hf₀,h₀]
    exact aux_base hs
  let v := fun t => column (A t) (f t) i
  obtain ⟨hv,hux⟩ := analytic_column hA hf hbase
  let χ := fun t j => (Z t j *ᵥ v t) i
  have hχ : AnalyticAt ℂ χ 0 :=
    analyticAt_pi_iff.mpr fun j => analytic_action (ha j) hv i
  have he : ∀ᶠ t in 𝓝 (0:E), v t i = 1 ∧ ∀ j, Z t j *ᵥ v t = χ t j • v t := by
    filter_upwards [hc,hr,hux] with t hct hrt hut
    obtain ⟨hi,hall⟩ := centralizer hut hrt
    refine ⟨hi,fun j => hall _ ?_⟩
    exact Commute.sum_left _ _ _ fun k _ => (hct (e k) j).smul_left _
  refine ⟨χ,hχ,?_,?_,?_⟩
  · funext j
    change (Z 0 j *ᵥ v 0) i = x i j
    rw [hd,Matrix.mulVec_diagonal,he.self_of_nhds.1,mul_one]
  · filter_upwards [he] with t ht
    exact ⟨v t,fun h => one_ne_zero (ht.1.symm.trans (congrFun h i)),ht.2⟩
  have ht : Tendsto (fun p : E × (κ → ℂ) => (p.1,tag p.2))
      (𝓝 ((0:E),x i)) (𝓝 ((0:E),d i)) := by
    have h : Continuous (fun p : E × (κ → ℂ) => (p.1,tag p.2)) := by
      unfold tag
      fun_prop
    exact h.continuousAt
  have hf' : Tendsto (@Prod.fst E (κ → ℂ)) (𝓝 ((0:E),x i)) (𝓝 0) :=
    continuous_fst.continuousAt
  filter_upwards [ht.eventually hu,hf'.eventually hux,hf'.eventually he] with p hp hbu hpv
  rintro ⟨u,hne,hj⟩
  have hw : A p.1 *ᵥ u = tag p.2 • u :=
    Bethe.weighted_mulVec (fun k => Z p.1 (e k)) c u (p.2 ∘ e) (fun k => hj (e k))
  have hz : eqn A (p.1,tag p.2) = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨u,hne,by rw [sub_mulVec,smul_mulVec,one_mulVec,hw,sub_self]⟩
  have hh : f p.1 = tag p.2 := hp hz
  rw [←hh] at hw
  have hnorm : u = u i • v p.1 := normalize hbu hw
  have hi : u i ≠ 0 := by
    intro he'
    rw [he',zero_smul] at hnorm
    exact hne hnorm
  funext j
  have h' := hj j
  rw [hnorm,mulVec_smul,hpv.2 j] at h'
  have he' := congrFun h' i
  simp only [Pi.smul_apply,smul_eq_mul,hpv.1,mul_one] at he'
  exact mul_right_cancel₀ hi ((mul_comm _ _).trans he')

end XXZ.Paper93B.HS.Line
end
