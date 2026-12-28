/- Port of this project's lean/XXZ/BetheJointStability.lean to Lean 4.36. -/
import XXZ.BetheSpectralApproximation

noncomputable section
open Filter Complex Polynomial Matrix Module
open scoped Topology
namespace XXZ.Bethe

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem weighted_mulVec {k : ℕ} (A : Fin k → Matrix n n ℂ) (t : ℂ)
    (w : n → ℂ) (p : Fin k → ℂ) (h : ∀ i, (A i).mulVec w=p i • w) :
    (∑ i, t^i.val • A i).mulVec w = (∑ i, t^i.val*p i) • w := by
  change Matrix.toLin' (∑ i, t^i.val • A i) w = _
  have hh i : Matrix.toLin' (A i) w = p i • w := h i
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hh,
    smul_smul,Finset.sum_smul]

theorem joint_for_combination {k : ℕ} (A : Fin k → Matrix n n ℂ)
    (h : ∀ i j, Commute (A i) (A j)) (t c : ℂ) (hc : c ∈ spectrum ℂ (∑ i, t^i.val • A i)) :
    ∃ (p : Fin k → ℂ) (v : n → ℂ), v≠0 ∧ (∀ i, (A i).mulVec v=p i • v) ∧
      (∑ i, t^i.val*p i)=c := by
  classical
  let G := ∑ i, t^i.val • A i
  let U := fun i => Matrix.toLin' (A i)
  let p := End.eigenspace (Matrix.toLin' G) c
  have com (i j) : Commute (U i) (U j) := by
    apply LinearMap.ext
    intro v
    change (A i).mulVec ((A j).mulVec v)=(A j).mulVec ((A i).mulVec v)
    simp only [Matrix.mulVec_mulVec,(h i j).eq]
  have cg (j) : Commute G (A j) := by
    exact Commute.sum_left _ _ _ (fun i _ => (h i j).smul_left _)
  obtain ⟨z,zn,hz⟩ := (XXZ.WallExchange.spectrum_mulVec_iff _ _).mp hc
  have nz : p≠⊥ := by
    intro e
    have hz' : z∈p := End.mem_eigenspace_iff.mpr hz
    exact zn (by simpa [e] using hz')
  have keep (i) : Set.MapsTo (U i) p p := by
    intro v hv
    apply End.mem_eigenspace_iff.mpr
    have he := End.mem_eigenspace_iff.mp hv
    have e : G.mulVec ((A i).mulVec v) = (A i).mulVec (G.mulVec v) := by
      simp only [Matrix.mulVec_mulVec,(cg i).eq]
    exact e.trans (by change U i ((Matrix.toLin' G) v) = _; rw [he,map_smul])
  obtain ⟨χ,x,hx,xn,all⟩ := exists_joint_eigenvector_in k U com p nz keep
  refine ⟨χ,x,xn,all,?_⟩
  have eq := (weighted_mulVec A t x χ all).symm.trans (End.mem_eigenspace_iff.mp hx)
  exact (smul_left_injective ℂ xn) eq

omit [DecidableEq n] in
private theorem mulVec_tendsto {T : Type*} {f : Filter T} {A : T → Matrix n n ℂ}
    {A₀ : Matrix n n ℂ} {v : T → n → ℂ} {v₀ : n → ℂ}
    (hA : Tendsto A f (𝓝 A₀)) (hv : Tendsto v f (𝓝 v₀)) (j : n) :
    Tendsto (fun s => (A s).mulVec (v s) j) f (𝓝 (A₀.mulVec v₀ j)) := by
  apply tendsto_finsetSum
  intro l _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA j) l).mul (tendsto_pi_nhds.mp hv l))

/-- A prescribed common eigenvalue tuple persists under finite-dimensional
commuting perturbations. The subsequence formulation allows arbitrary rates
and arbitrarily defective matrices at the limiting point. -/
theorem subsequence_joint_spectrum_tendsto [Nonempty n] {k : ℕ}
    (A : ℕ → Fin k → Matrix n n ℂ) (A₀ : Fin k → Matrix n n ℂ)
    (comm : ∀ s i j, Commute (A s i) (A s j))
    (close : ∀ i, Tendsto (fun s => A s i) atTop (𝓝 (A₀ i)))
    (χ : Fin k → ℂ) (w : n → ℂ) (wn : w≠0) (hw : ∀ i, (A₀ i).mulVec w=χ i • w) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → Fin k → ℂ) (v : ℕ → n → ℂ), StrictMono φ ∧
      (∀ s, v s≠0 ∧ ∀ i, (A (φ s) i).mulVec (v s)=b s i • v s) ∧
      ∀ i, Tendsto (fun s => b s i) atTop (𝓝 (χ i)) := by
  classical
  let S := fun i => (A₀ i).charpoly.roots.toFinset
  obtain ⟨t,distinguish⟩ := exists_separating_linear_combination S χ
  let G := fun s => ∑ i : Fin k, t^i.val • A s i
  let G₀ := ∑ i : Fin k, t^i.val • A₀ i
  let c := ∑ i : Fin k, t^i.val*χ i
  have gc : Tendsto G atTop (𝓝 G₀) := tendsto_finsetSum _ (fun i _ => (close i).const_smul _)
  have mem : c ∈ spectrum ℂ G₀ :=
    (XXZ.WallExchange.spectrum_mulVec_iff _ _).mpr ⟨w,wn,weighted_mulVec A₀ t w χ hw⟩
  obtain ⟨b,hb,bl⟩ := exists_spectral_value_tendsto G G₀ c mem gc
  choose μ v vn eigen weight using fun s => joint_for_combination (A s) (comm s) t (b s) (hb s)
  let y := fun s => ((‖v s‖:ℝ):ℂ)⁻¹ • v s
  have normy (s) : ‖y s‖=1 := by simp [y,norm_smul,Complex.norm_real,norm_ne_zero_iff.mpr (vn s)]
  have ey (s i) : (A s i).mulVec (y s)=μ s i • y s := by
    change Matrix.toLin' (A s i) (_ • v s)=_
    rw [map_smul]; change _ • (A s i).mulVec (v s)=_; rw [eigen]
    exact smul_comm _ _ _
  have sph (s) : y s∈Metric.sphere 0 1 := by simpa [Metric.mem_sphere] using normy s
  obtain ⟨x,hx,φ,hφ,limit⟩ := (isCompact_sphere (0:n→ℂ) 1).tendsto_subseq sph
  have xn : x≠0 := by intro e; simp [e] at hx
  obtain ⟨j,jx⟩ := Function.ne_iff.mp xn
  change x j≠0 at jx
  let γ := fun i => (A₀ i).mulVec x j / x j
  have value (i) : Tendsto (fun s => μ (φ s) i) atTop (𝓝 (γ i)) := by
    have den := tendsto_pi_nhds.mp limit j
    apply ((mulVec_tendsto ((close i).comp hφ.tendsto_atTop) limit j).div den jx).congr'
    filter_upwards [den.eventually_ne jx] with s hs
    change y (φ s) j≠0 at hs
    change (A (φ s) i).mulVec (y (φ s)) j / y (φ s) j = μ (φ s) i
    rw [ey,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hs]
  have member (i) : γ i∈S i := by
    apply Multiset.mem_toFinset.mpr
    apply (spectral_root_iff _ _).mpr
    apply transfer_spectrum_of_tendsto ((close i).comp hφ.tendsto_atTop) (value i)
    exact .of_forall fun l => (XXZ.WallExchange.spectrum_mulVec_iff _ _).mpr
      ⟨v (φ l),vn _,eigen _ _⟩
  have weightlim : Tendsto (fun s => ∑ i : Fin k, t^i.val*μ (φ s) i)
      atTop (𝓝 (∑ i : Fin k, t^i.val*γ i)) :=
    tendsto_finsetSum _ (fun i _ => (value i).const_mul _)
  have tag : (∑ i : Fin k, t^i.val*γ i)=c :=
    tendsto_nhds_unique weightlim (((bl.comp hφ.tendsto_atTop).congr' (.of_forall fun s => (weight (φ s)).symm)))
  have done := distinguish γ member tag
  exact ⟨φ,fun s => μ (φ s),fun s => v (φ s),hφ,fun s => ⟨vn _,eigen _⟩,fun i => done ▸ value i⟩

end XXZ.Bethe
