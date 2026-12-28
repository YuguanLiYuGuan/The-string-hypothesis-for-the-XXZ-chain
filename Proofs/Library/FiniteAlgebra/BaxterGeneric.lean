import XXZ.PhaseThreeBaxterRows

/-! The polynomial transfer identity kills the maximal minors on a
dense set of inhomogeneous chains. Continuity removes the site shifts.
No simplicity of the energy is used. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Matrix.Norms.Operator Topology
namespace XXZ.Step60.Fusion
open Step33 Step37 FcWronskian
variable {n : ℕ} {η : ℝ}

theorem generic_minor (hη : 0 < η) {θ : FcSite n} {p : FcRead n}
    (hf : fcReadEigen n η p θ) (u : Fin (n+1) → FcParameter) :
    alt (fun i => siteRow θ η (u i).val) = 0 := by
  obtain ⟨v,w,τ,hv,hw,hs,ht,he,hr⟩ := hf
  apply zero_of_span _ v (fc_joint_basis _ v w hv hw hr)
  intro k
  let b (i : Fin (n+1)) (j : Fin (n+1)) := rowValue η (u i).val
    (normDen n η (u i).val * τ k (u i)) (numeratorA θ η (u i).val)
    (numeratorD θ η (u i).val) j.val
  have hb : (Matrix.of b).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun j => (Q n (w k)).coeff j.val,?_,?_⟩
    · intro hz
      have hc := congrFun hz (Fin.last n)
      have hq := Q_leading n (w k)
      have h1 := hq.1.coeff_natDegree
      rw [hq.2] at h1
      exact one_ne_zero (h1.symm.trans hc)
    · exact funext fun i => eigen_recurrence hη (hs k) _ _ (ht k (u i))
  rw [alt_eigen _ b,hb,zero_smul]
  intro i j
  exact rowOp_eigen _ _ _ _ _ _ _ (by rw [smul_mulVec,he,smul_smul]) _

theorem continuous_alt {m : ℕ} {α : Type*} [TopologicalSpace α]
    (W : α → Fin m → Fin m → FcMat n) (hW : ∀ i j, Continuous (fun t => W t i j)) :
    Continuous (fun t => alt (W t)) := by
  have hprod (σ : Equiv.Perm (Fin m)) (l : List (Fin m)) :
      Continuous (fun t => (l.map (fun j => W t (σ j) j)).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact (hW (σ i) i).mul ih
  apply continuous_finsetSum
  intro σ _
  have h := hprod σ (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs,one_smul] using h
  · simpa only [hs,Units.neg_smul,one_smul,Pi.neg_def] using h.neg

theorem homogeneous_minor (n : ℕ) (hη : 0 < η) (u : Fin (n+1) → FcParameter) :
    alt (fun i => siteRow 0 η (u i).val) = 0 := by
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hη (paired_physical n hη)
  have hc : Continuous (fun θ : FcSite n => alt (fun i => siteRow θ η (u i).val)) := by
    apply continuous_alt
    intro i j
    have hT := fcTransfer_continuous (L := 2*n) n η (u i).val
    unfold siteRow rowOp numeratorA numeratorD sitePower s
    fun_prop
  exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr
    (fun _ h => generic_minor hη h u) (mem_of_mem_nhds hp)

end XXZ.Step60.Fusion

