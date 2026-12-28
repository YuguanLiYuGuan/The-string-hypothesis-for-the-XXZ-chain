import AnnalsGibbs.ClaudeTBARes5
import AnnalsGibbs.ClaudeTBARes8
import AnnalsGibbs.ClaudeTBASplitC6
import AnnalsGibbs.ClaudeTBATermE5

/-!
# (5.23) at every value of the boundary parameters, and Theorem A at rational angles

Let 0 < α = p/s ≤ 1/2 in lowest terms, s = D_J.  For each parity of the length the multiplier m of (2.4) is either identically one
(resonance) or different from one at all points with x ≠ 0.  The module combines the two cases of 11_resonance.tex:188-265.

* `OffIn`: the inputs for a parity without resonance, and `OffIn.of_mean`: they follow from the eigenbasis of Lemma 5.4 and (5.18)
  in the norm of the sector state.
* `ResIn` (`ClaudeTBARes7`): the inputs for a resonant parity, and `ResIn.of_mean` (`ClaudeTBARes8`): they follow from the
  operator estimates at the neighbouring values of the boundary parameter.
* `FreeIn`: the chain with free ends, which gives (5.20).
* `Sec53`: the inputs of Section 5.3 for both parities, and `Sec53.limitDp`: (5.23) in the form used by the theorems on the roots.
* `odd_last`: (5.24) from (5.25), in the form of the last field of `Sec53`.
* `thmA_rational_res`, `thmAii_rational_res`, `thmA_rational_large_res`: Theorem A at rational angles with these inputs in place
  of (5.23).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang Inv

section Off
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {s : ℕ} {p : ℤ} {α : ℝ} {e : Ends} {k : ℕ} {P : ∀ L, Measure (Ω L)}
  {n : ∀ L, Ω L → ℕ} {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool} {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ}

/-- The inputs of Section 5.3 for the lengths of a parity k at which the multiplier (2.4) is not identically one.

`line`: for each eigenvector a the branch of its Baxter polynomial in the anisotropy (11_resonance.tex:17-20).
`first`: (5.18), E_L|M_1'/(rL) - (mμ_0+μ_s)| → 0 at almost every w = x + i(π+y), |y| < π/s, x ≠ 0, along the lengths of
parity k. -/
structure OffIn (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (k : ℕ) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (ω : ∀ L, Ω L → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ) (μ₀ μ₁ : ℂ → ℂ) : Prop where
  line : ∀ L, L % 2 = k → ∀ a, Line s (eta0 α) (Qplane (r L a)) (ω L a) (q L a)
  first : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => ∫⁻ a, ‖M1 e s (eta0 α) L (ω L a) (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) -
    (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x))‖ₑ ∂P L) (Par k) (𝓝 0)

/-- `LastLevel` along the lengths of parity k.  At the other lengths the constant branch is used. -/
theorem OffIn.last (H : OffIn s p α e k P r ω q μ₀ μ₁) (hα : (s:ℝ) * α = p) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (h32 : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) :
    ∃ (ω' : ∀ L, Ω L → ℂ) (q' : ∀ L, Ω L → ℂ → ℂ → ℂ), LastLevel (Par k) s p α e P r ω' q' F μ₀ μ₁ := by
  classical
  choose θ hθ using fun L a => line_const (s := s) (r L a) hα
  refine ⟨fun L a => if L % 2 = k then ω L a else θ L a, fun L a => if L % 2 = k then q L a else fun _ v =>
    Qplane (r L a) (v - eta0 α), fun L a => ?_, h32, ?_⟩
  · by_cases hL : L % 2 = k
    · simp only [hL, ite_true]; exact H.line L hL a
    · simp only [hL, ite_false]; exact hθ L a
  · filter_upwards [H.first] with x h1 hx
    refine (h1 hx).congr' (mem_of_superset (Par_mem k) fun L hL => ?_)
    have hL : L % 2 = k := hL
    rw [mem_ofPred_eq]
    simp only [hL, ite_true]

variable [∀ L, Fintype (Ω L)] {V : ℕ → Type*} [∀ L, NormedAddCommGroup (V L)] [∀ L, InnerProductSpace ℂ (V L)]
  [∀ L, CompleteSpace (V L)]

/-- The inputs without resonance from the eigenbasis of Lemma 5.4 and (5.18) in the norm of the sector state. -/
theorem OffIn.of_mean [∀ L, MeasurableSingletonClass (Ω L)] [∀ L, IsProbabilityMeasure (P L)] {ρ : ∀ L, V L →L[ℂ] V L}
    {ω : ℕ → ℂ} {A B C D : ∀ L, ℂ → ℂ → V L →L[ℂ] V L} {ψ : ∀ L, Ω L → ℂ → V L} (hs : 1 ≤ s)
    (hα : (s:ℝ) * α = p) (hη : Complex.sinh (eta0 α) ≠ 0)
    (M : EigChain s α e k P ρ ω A B C D ψ (fun L a => Qplane (r L a)) q) (h518 : First s p α e k ρ ω C D μ₀ μ₁) :
    OffIn s p α e k P r (fun L _ => ω L) q μ₀ μ₁ where
  line L hL a := (M.op L hL).line a
  first := M.first_eig h518 hs hα hη

/-- The two parity classes together. -/
theorem LastLevel.of_off (H : ∀ k < 2, OffIn s p α e k P r ω q μ₀ μ₁) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (h32 : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) :
    LastLevel atTop s p α e P r ω q F μ₀ μ₁ where
  line L a := (H (L % 2) (Nat.mod_lt _ (by norm_num))).line L rfl a
  small := h32
  first := by
    filter_upwards [(H 0 (by norm_num)).first, (H 1 (by norm_num)).first] with x h0 h1 hx
    rw [← Par_sup]
    exact (h0 hx).sup (h1 hx)

end Off

/-! ### All inputs of Section 5.3 -/

section Inputs
variable {Ω Ω' : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, MeasurableSpace (Ω' L)]

/-- The chain with free ends at the same α, b, z, which is used for (5.20) (11_resonance.tex:188-192).

`conj`: the roots are invariant under conjugation.  `hol`: the functions F_ij are holomorphic off Re w = 0 and are the sums (2.8)
wherever no Baxter factor vanishes.  `est`: (P1)-(P3) of Section 3.2 at the last level D = s, with Im d'_s(x) = πf(x).
`last`: the inputs of Section 5.3 for this chain; its multiplier is one. -/
structure FreeIn (α : ℝ) (J : ℕ) (p : ℤ) (f : ℝ → ℝ) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (d : ℂ → ℂ) (ω : ∀ L, Ω L → ℂ)
    (q : ∀ L, Ω L → ℂ → ℂ → ℂ) (μ₀ μ₁ : ℂ → ℂ) : Prop where
  conj : ∀ L a, ∃ σ : Equiv.Perm (Fin (n L a)), ∀ i, cylP (r L a (σ i)) = reflCyl (cylP (r L a i))
  hol : ∀ L a, HolExt ((Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L a)) (π*α) {0} (F L a)
  est : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
    (fun L => (Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => (Ends.op 0 0).r * L) (dimR α J) f d
  last : LastLevel atTop (dimR α J) p α (.op 0 0) P r ω q F μ₀ μ₁

variable [∀ L, Fintype (Ω L)] {V : ℕ → Type*} [∀ L, NormedAddCommGroup (V L)] [∀ L, InnerProductSpace ℂ (V L)]
  [∀ L, CompleteSpace (V L)]

/-- The inputs of Section 5.3 for (5.23) at α = p/s, s = D_J, for the chains with the ends e, in addition to (P1)-(P3).

`small`: Proposition 3.2 at the last level, C_*/h_0 → 0 in probability, uniformly on compact subsets of |y| < π/s, x ≠ 0.
`off`: for a parity whose multiplier (2.4) is not identically one, the branches in the anisotropy and (5.18).
`res`: for a parity whose multiplier is identically one, the inputs at the neighbouring values of the boundary parameter, with
U(w) = φ'(w)/φ(w) - d_s(w-iπ) from (3.14).
`free`: the chain with free ends.
`cont₀`, `cont₁`, `odd`: the functions μ_0 and μ_s of (5.17) are continuous in w, and μ_0 - μ_s is given by (5.24). -/
structure Sec53 (α : ℝ) (J : ℕ) (p : ℤ) (b z : ℝ) (e : Ends) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (d : ℂ → ℂ) (ω : ∀ L, Ω L → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ)
    (B₀ : ∀ L, OrthonormalBasis (Ω L) ℂ (V L)) (ρ : ∀ L, ℂ → V L →L[ℂ] V L) (ωl : ℕ → ℂ)
    (A B C D : ∀ L, ℂ → ℂ → ℂ → V L →L[ℂ] V L) (ψ : ∀ L, ℂ → Ω L → ℂ → V L) (Ql : ∀ L, ℂ → Ω L → ℂ → ℂ)
    (ql : ∀ L, ℂ → Ω L → ℂ → ℂ → ℂ) (𝔊 : ℕ → Filter ℂ) (P' : ∀ L, Measure (Ω' L)) {n' : ∀ L, Ω' L → ℕ}
    (r' : ∀ L a, Fin (n' L a) → ℂ ⊕ Bool) (F' : ∀ L, Ω' L → ℕ → ℕ → ℂ → ℂ) (d' : ℂ → ℂ) (ω' : ∀ L, Ω' L → ℂ)
    (q' : ∀ L, Ω' L → ℂ → ℂ → ℂ) (μ₀ μ₁ : ℂ → ℂ) : Prop where
  small : ProbZero P (Str (dimR α J)) fun L a w => F L a 1 (dimR α J) w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w
  off : ∀ k < 2, ¬ Resonant e (dimR α J) p (eta0 α) k → OffIn (dimR α J) p α e k P r ω q μ₀ μ₁
  res : ∀ k < 2, Resonant e (dimR α J) p (eta0 α) k →
    ResIn (dimR α J) p α e k P r B₀ ρ ωl A B C D ψ Ql ql 𝔊 (Ulast d) μ₀ μ₁
  free : FreeIn α J p (fDf α (fun i => (hole α b z i).fn) J) P' r' F' d' ω' q' μ₀ μ₁
  cont₀ : ContinuousOn μ₀ (Str (dimR α J))
  cont₁ : ContinuousOn μ₁ (Str (dimR α J))
  odd : ∀ x ∈ Dom (dimR α J), μ₀ (wp x) - μ₁ (wp x) = oddP α J b z (wL x)

variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω' L)] [∀ L, Countable (Ω' L)]
  {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)] {P' : ∀ L, Measure (Ω' L)} [∀ L, IsProbabilityMeasure (P' L)]
  {α b z : ℝ} {J : ℕ} {p : ℤ} {e : Ends} {n : ∀ L, Ω L → ℕ} {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool}
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ}
  {B₀ : ∀ L, OrthonormalBasis (Ω L) ℂ (V L)} {ρ : ∀ L, ℂ → V L →L[ℂ] V L} {ωl : ℕ → ℂ}
  {A B C D : ∀ L, ℂ → ℂ → ℂ → V L →L[ℂ] V L} {ψ : ∀ L, ℂ → Ω L → ℂ → V L} {Ql : ∀ L, ℂ → Ω L → ℂ → ℂ}
  {ql : ∀ L, ℂ → Ω L → ℂ → ℂ → ℂ} {𝔊 : ℕ → Filter ℂ} {n' : ∀ L, Ω' L → ℕ} {r' : ∀ L a, Fin (n' L a) → ℂ ⊕ Bool}
  {F' : ∀ L, Ω' L → ℕ → ℕ → ℂ → ℂ} {d' : ℂ → ℂ} {ω' : ∀ L, Ω' L → ℂ} {q' : ∀ L, Ω' L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ}

/-- **(5.23)**, eq:Pconv, at rational angles 0 < α = p/s ≤ 1/2, s = D_J, for all physical ends, with or without resonance.  Let
the roots be invariant under conjugation, let F_ij be the holomorphic functions given by (2.8), let (P1)-(P3) hold at the last
level D = s, and let the inputs `Sec53` of Section 5.3 hold.  Then (rL)⁻¹ Q'(w-η₀)/Q(w-η₀), w = x + i(π+y), converges to the
function 𝒫 of (5.21), (5.24), in measure on compact subsets of |y| < π/s, x ≠ 0. -/
theorem Sec53.limitDp {d : ℂ → ℂ} (H : Sec53 α J p b z e P r F d ω q B₀ ρ ωl A B C D ψ Ql ql 𝔊 P' r' F' d' ω' q' μ₀ μ₁)
    (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (he : UnitTwist e)
    (hr : ∀ L a, ∃ σ : Equiv.Perm (Fin (n L a)), ∀ i, cylP (r L a (σ i)) = reflCyl (cylP (r L a i)))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α J)
      (fDf α (fun i => (hole α b z i).fn) J) d) {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L a => Qplane (r L a) := by
  have h1 := last_one_lt hJ hp
  have hc := last_coprime hJ hp
  have hη := sinh_eta0 h1 hp hc
  have h0 := last_re hJ e r hr hF h34 he
  have h20 := sum_last_of hJ hp h34.hol h0 h34.p3 r' H.free.conj H.free.hol H.free.est H.free.last H.cont₀ H.cont₁
  refine limitDp_last hJ e r fun k hk => ?_
  by_cases hR : Resonant e (dimR α J) p (eta0 α) k
  · refine ((H.res k hk hR).van he h1 hp hc hη hR (fun w hw => ?_) (Ulast_cont hJ h34.hol) H.cont₀ H.cont₁ hF H.small).congr
      (Eventually.of_forall fun L a => ae_of_all _ fun x hx => ?_)
    · rw [h20 w hw]; unfold Ulast; ring
    · rw [calP_last hJ hIs h34.hol h0 h34.p3 hx (H.odd x hx)]
  · obtain ⟨ω₁, q₁, h2⟩ := (H.off k hk hR).last hp H.small
    exact van_off hJ hp e he r hr hF h34 h2 H.cont₀ H.cont₁ h20 H.odd hIs hR

/-! ### Theorem A at rational angles -/

/-- **Theorem A(i) at rational angles, from the estimates of Sections 3.2 and 5.3.**  Let 0 < α = p/s ≤ 1/2, Δ = cos πα, s = D_J.
Let z satisfy P_z(b,z) = ν - 1/2, and let ρ_j, ρ_- be the equilibrium densities of (4.22) at (b,z).  Let the premises on the
roots, their number and the functions F_ij be those of `Inv.thmA_rational_of_est`, let (P1)-(P3) hold for the lengths D_j of the J
rows, and let the inputs `Sec53` of Section 5.3 hold in place of (5.23).  Then Σ_j u_j ∫ρ_j + v_J ∫ρ_- = ν, and in probability
μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends to the measure of the strings of Definition 1.1, both
terminal species included; no mass escapes to the ends.
The sets Ω_L are finite, and for a resonant parity the sign ω_* in `ResIn` depends on L only.  For twists and odd p this means
that P_L is the law in a sector N = M_L; `Chain.full_of_sectors` then gives the full ensemble. -/
theorem thmA_rational_res {ν : ℝ} {d : ℕ → ℂ → ℂ}
    (H : Sec53 α J p b z e P r F (d J) ω q B₀ ρ ωl A B C D ψ Ql ql 𝔊 P' r' F' d' ω' q' μ₀ μ₁)
    (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (he : UnitTwist e)
    (hr : ∀ L a, ∃ σ : Equiv.Perm (Fin (n L a)), ∀ i, cylP (r L a (σ i)) = reflCyl (cylP (r L a i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {a | ε ≤ |(n L a : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {a | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L a)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  have h3 := exists_I hJ.isLen b z hJ.one_le le_rfl
  have hIs : DataRow α b z J _ := ⟨h3.1, h3.2.1, h3.2.2⟩
  exact Inv.thmA_rational_of_est P hJ hd e he r hr hν hF h34 hIs (H.limitDp hJ hp he hr hF (h34 J hJ.one_le le_rfl) hIs)

/-- **Theorem A(ii) at rational angles, from the estimates of Sections 3.2 and 5.3.**  Under the hypotheses of
`thmA_rational_res` all but o(L) of the physical roots are covered by disjoint strings of the types of Definition 1.1, whose
largest deviation tends to zero in probability, and the centres of each type have the density ρ_j per site. -/
theorem thmAii_rational_res {ν : ℝ} {d : ℕ → ℂ → ℂ}
    (H : Sec53 α J p b z e P r F (d J) ω q B₀ ρ ωl A B C D ψ Ql ql 𝔊 P' r' F' d' ω' q' μ₀ μ₁)
    (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (he : UnitTwist e)
    (hr : ∀ L a, ∃ σ : Equiv.Perm (Fin (n L a)), ∀ i, cylP (r L a (σ i)) = reflCyl (cylP (r L a i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {a | ε ≤ |(n L a : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) :
    Asg.Assigned P e.r volume (fun i : Sp J => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (Asg.halfR e) fun L a i => Asg.posP (r L a i) := by
  have h3 := exists_I hJ.isLen b z hJ.one_le le_rfl
  have hIs : DataRow α b z J _ := ⟨h3.1, h3.2.1, h3.2.2⟩
  exact Inv.thmAii_rational_of_est P hJ hd e he r hr hν hF h34 hIs (H.limitDp hJ hp he hr hF (h34 J hJ.one_le le_rfl) hIs)

/-- **Theorem A at rational angles 1/2 < α < 1, from the estimates of Sections 3.2 and 5.3**: under the hypotheses of
`thmA_rational_res` for the roots w at the transformed parameters (1-α, -b, z), the string measure (1.6) at (α, b, z) has the mass
ν, the normalized counting measures of the points w + iπ converge to it weakly in probability on the cylinder with its two ends,
and these points form strings with the lengths, angles and densities of Definition 1.1 at (α, b, z). -/
theorem thmA_rational_large_res {ν : ℝ} {d : ℕ → ℂ → ℂ} (h : 1/2 < α) (h1 : α < 1)
    (H : Sec53 (1-α) J p (-b) z e P r F (d J) ω q B₀ ρ ωl A B C D ψ Ql ql 𝔊 P' r' F' d' ω' q' μ₀ μ₁)
    (hJ : Complete (1-α) J) (hp : ((dimR (1-α) J : ℕ) : ℝ) * (1-α) = p)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (he : UnitTwist e)
    (hr : ∀ L a, ∃ σ : Equiv.Perm (Fin (n L a)), ∀ i, cylP (r L a (σ i)) = reflCyl (cylP (r L a i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {a | ε ≤ |(n L a : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L a)) (π*(1-α)) {0} (F L a))
    (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR (1-α) j)
      (fDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j) (d j)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {a | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L a)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L a i => Asg.posP (shiftP (r L a i)) := by
  have h3 := exists_I hJ.isLen (-b) z hJ.one_le le_rfl
  have hIs : DataRow (1-α) (-b) z J _ := ⟨h3.1, h3.2.1, h3.2.2⟩
  exact Inv.thmA_rational_large_of_est P h h1 hJ hd e he r hr hν hF h34 hIs
    (H.limitDp hJ hp he hr hF (h34 J hJ.one_le le_rfl) hIs)

end Inputs

/-- **(5.24) from (5.25)**, in the form of the last field of `Sec53`.  D(b, w̃) stands for μ_0 - μ_s at w = w̃ + iπ.  Let D be
real analytic in b for real w̃ = x₀ ≠ 0 and holomorphic in w̃ on |Im w̃| < π/s on each side of Re w̃ = 0, and let (5.25) hold for
eigenvalues with the scalar identities at the extra site (`Plane.Term.OddTaylor`).  Then (5.24) holds for μ_0 and μ_s. -/
theorem odd_last {α b z : ℝ} {J p : ℕ} (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) {D : ℝ → ℂ → ℂ}
    (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J}) (h525 : Term.OddTaylor α J p z D) {μ₀ μ₁ : ℂ → ℂ}
    (hD : ∀ x ∈ Dom (dimR α J), μ₀ (wp x) - μ₁ (wp x) = D b (wL x)) :
    ∀ x ∈ Dom (dimR α J), μ₀ (wp x) - μ₁ (wp x) = oddP α J b z (wL x) := fun x hx => by
  rw [hD x hx]
  refine Term.odd_of_chain hJ hp z hb hw h525 b (by rw [wL_re]; exact hx.2) ?_
  have h1 : (wL x).im = x.2 := by simp [wL]
  rw [h1, ← strip_width hJ, last_width hJ]
  exact hx.1

#print axioms Sec53.limitDp
#print axioms thmA_rational_res
#print axioms thmAii_rational_res
#print axioms thmA_rational_large_res
#print axioms odd_last
end XXZ.AnnalsGibbs.TBA.Res
