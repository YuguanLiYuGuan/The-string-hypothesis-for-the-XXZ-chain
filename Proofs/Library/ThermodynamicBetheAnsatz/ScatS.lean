import AnnalsGibbs.ClaudeTBAScatI

/-!
Theorem 7.1 for the easy-plane tables, with sums over all species, including + and -: the
equations (7.5), (7.6), (7.7) at equilibrium.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-! ### Sums over species -/

/-- The species of a table with N rows. -/
abbrev Sp (N : ℕ∞) := {i : Species // i.mem N}

/-- The species of an infinite table. -/
def spTop : ℕ ≃ Sp ⊤ where
  toFun j := ⟨U (j+1), ⟨Nat.succ_pos j, le_top⟩⟩
  invFun i := i.1.idx - 1
  left_inv j := by simp [idx]
  right_inv i := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | U j => have := hi.1; exact Subtype.ext (congrArg U (show j - 1 + 1 = j by omega))
    | V j => exact absurd hi.2 (ENat.natCast_ne_top j)

theorem hasSum_sp {f : Species → ℝ} {S : ℝ} :
    HasSum (fun i : Sp N => f i) S ↔ HasSum (spc N (fun j => f (U j)) (fun j => f (V j))) S := by
  induction N using ENat.recTopCoe with
  | top =>
    rw [spc_top, ← spTop.hasSum_iff]
    exact Iff.rfl
  | coe J =>
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · -- there are no species
      have e1 : IsEmpty (Sp ((0:ℕ):ℕ∞)) := ⟨fun i => by
        obtain ⟨i, hi⟩ := i
        cases i with
        | U j => have h1 := hi.1; have h2 : j ≤ 0 := by exact_mod_cast hi.2
                 omega
        | V j => have h1 := hi.1; have h2 : j = 0 := by exact_mod_cast hi.2
                 omega⟩
      have e2 : spc ((0:ℕ):ℕ∞) (fun j => f (U j)) (fun j => f (V j)) = fun _ => 0 :=
        funext fun j => spc_gt (by exact_mod_cast Nat.succ_pos j)
      have e3 : (fun i : Sp ((0:ℕ):ℕ∞) => f i) = fun _ => 0 := funext fun i => (e1.false i).elim
      rw [e2, e3]
      exact ⟨fun h => by rw [h.unique hasSum_zero]; exact hasSum_zero,
        fun h => by rw [h.unique hasSum_zero]; exact hasSum_zero⟩
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by omega⟩
    have h1 := hasSum_spc t (fun j => f (U j)) (fun j => f (V j))
    have h2 : HasSum (fun i : Sp ((t+1:ℕ):ℕ∞) => f i)
        ((∑ j ∈ Finset.range (t+1), f (U (j+1))) + f (V (t+1))) := by
      have hU : Function.Injective fun j : ℕ => U (j+1) := fun a b h => by
        have h3 : a + 1 = b + 1 := Species.U.inj h
        omega
      have hm : ∀ i : Species, i.mem ((t+1:ℕ):ℕ∞) ↔
          i ∈ (Finset.range (t+1)).image (fun j => U (j+1)) ∪ {V (t+1)} := by
        intro i
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        cases i with
        | U j =>
          constructor
          · intro h
            have h4 : j ≤ t + 1 := by exact_mod_cast h.2
            have h5 := h.1
            exact Or.inl ⟨j-1, by omega, congrArg U (by omega)⟩
          · rintro (⟨k, hk, h⟩ | h)
            · obtain rfl : k + 1 = j := Species.U.inj h
              exact ⟨by omega, by exact_mod_cast hk⟩
            · cases h
        | V j =>
          constructor
          · intro h
            have h4 : j = t + 1 := by exact_mod_cast h.2
            exact Or.inr (congrArg V h4)
          · rintro (⟨k, hk, h⟩ | h)
            · cases h
            · obtain rfl : j = t + 1 := Species.V.inj h
              exact ⟨by omega, rfl⟩
      have h3 := ((Finset.range (t+1)).image (fun j => U (j+1)) ∪ {V (t+1)}).hasSum f
      rw [Finset.sum_union (by
        rw [Finset.disjoint_singleton_right]
        simp), Finset.sum_image (fun a _ b _ h => hU h), Finset.sum_singleton] at h3
      exact (Equiv.hasSum_iff (Equiv.subtypeEquivRight hm)).2 h3
    exact ⟨fun h => by rw [h.unique h2]; exact h1, fun h => by rw [h.unique h1]; exact h2⟩

theorem summable_sp {f : Species → ℝ} :
    Summable (fun i : Sp N => f i) ↔ Summable (spc N (fun j => f (U j)) (fun j => f (V j))) :=
  ⟨fun ⟨S, h⟩ => ⟨S, hasSum_sp.1 h⟩, fun ⟨S, h⟩ => ⟨S, hasSum_sp.2 h⟩⟩

theorem spc_congr {f f' g g' : ℕ → ℝ} (hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → f j = f' j)
    (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) = N → g j = g' j) : spc N f g = spc N f' g' := by
  funext j
  unfold spc
  congr 1
  · by_cases h : ((j+1:ℕ):ℕ∞) ≤ N
    · rw [ite_eq_left h, ite_eq_left h, hf _ (by omega) h]
    · rw [ite_eq_right h, ite_eq_right h]
  · by_cases h : ((j+1:ℕ):ℕ∞) = N
    · rw [ite_eq_left h, ite_eq_left h, hg _ (by omega) h]
    · rw [ite_eq_right h, ite_eq_right h]

/-- On a finite table every sum over species converges. -/
theorem summable_fin (hL : IsLen α N) (hN : N ≠ ⊤) (f : Species → ℝ) :
    Summable fun i : Sp N => f i := by
  obtain ⟨J, rfl⟩ := ENat.ne_top_iff_exists.1 hN
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
  exact summable_sp.2 (hasSum_spc t _ _).summable

/-! ### The equilibrium of the species -/

/-- The total densities T_i of the species at equilibrium; T_+ = T_-. -/
def TS (α b z : ℝ) : Species → ℝ → ℝ
  | U j => TE α b z j
  | V j => TE α b z j

/-- The densities ρ_i of the species at equilibrium. -/
def rS (N : ℕ∞) (α b z : ℝ) : Species → ℝ → ℝ
  | U j => rhoE N α b z j
  | V j => fun x => TE α b z j x * thm α z j (lE α b z j x)

/-- ℓ_i = log((T_i - ρ_i)/ρ_i). -/
def ellS (N : ℕ∞) (α b z : ℝ) (i : Species) (x : ℝ) : ℝ :=
  Real.log ((TS α b z i x - rS N α b z i x) / rS N α b z i x)

/-- R_i = log(1 + e^{-ℓ_i}). -/
def RS (N : ℕ∞) (α b z : ℝ) (i : Species) (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-ellS N α b z i x))

theorem log_fill {T : ℝ} (hT : 0 < T) (l : ℝ) :
    Real.log ((T - T * (1 + Real.exp l)⁻¹) / (T * (1 + Real.exp l)⁻¹)) = l := by
  have h := Real.exp_pos l
  have e : (T - T * (1 + Real.exp l)⁻¹) / (T * (1 + Real.exp l)⁻¹) = Real.exp l := by
    field_simp; ring
  rw [e, Real.log_exp]

theorem TE_pos (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    0 < TE α b z j x := (pos_all hL.pos hL.le_half b z j h1 (hL.eq_len ▸ h2) x).1

theorem ellS_U (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ellS N α b z (U j) = ellU N α b z j := by
  funext x
  have e : rS N α b z (U j) x = TE α b z j x * (1 + Real.exp (ellU N α b z j x))⁻¹ := by
    rw [← thE_ell]; rfl
  unfold ellS
  rw [e]
  exact log_fill (TE_pos hL b z h1 h2 x) _

theorem ellS_V (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) = N) :
    ellS N α b z (V j) = ellV α b z j := by
  funext x
  have e : rS N α b z (V j) x = TE α b z j x * (1 + Real.exp (ellV α b z j x))⁻¹ := by
    rw [← thm_ell]; rfl
  unfold ellS
  rw [e]
  exact log_fill (TE_pos hL b z h1 h2.le x) _

theorem RS_U (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    RS N α b z (U j) = RU N α b z j := by
  funext x; unfold RS RU soft; rw [ellS_U hL b z h1 h2]

theorem RS_V (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) = N) :
    RS N α b z (V j) = RV α b z j := by
  funext x; unfold RS RV soft; rw [ellS_V hL b z h1 h2]

/-- ℓ_+ + ℓ_- = -(u+v) z. -/
theorem ell_sum (b z : ℝ) {j : ℕ} (h2 : (j:ℕ∞) = N) (x : ℝ) :
    ellU N α b z j x + ellV α b z j x = -(((row α j).u + (row α j).v) * z) := by
  unfold ellU ellV Step.gam
  rw [ite_eq_left h2]; push_cast; ring

/-- The equation T = e₁ s_α + 𝒦ᵀ H holds at every point at equilibrium. -/
theorem TE_eq (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    Tst α N (holes N (TE α b z) (rhoE N α b z) (tauE N α b z)) j x = TE α b z j x := by
  have hN := hL.eq_len
  have h3 := (planeSol hL.pos hL.le_half b z).lin j h1 (hN ▸ h2) x
  rw [← hN] at h3
  refine Eq.trans ?_ h3.symm
  unfold Tst KPt
  rw [KP_congr (h := fun i y => (row α i).σ * holes N (TE α b z) (rhoE N α b z) (tauE N α b z) i y)
      (h' := fun i y => (row α i).σ * (hole α b z i).fn y)
      (fun i h4 h5 y => by rw [holes_eq hL b z h4 h5 y]) h1 h2 x]

/-! ### The kernels of the terminal species -/

section Minus
variable (hL : IsLen α N) {J : ℕ} (hJ : (J:ℕ∞) = N)
include hL hJ

theorem conv_minus_left (j : Sp N) (g : ℝ → ℝ) (x : ℝ) :
    conv (B α (V J) j) g x = - conv (B α (U J) j) g x := by
  obtain ⟨h1, hd⟩ := hL.last J hJ.symm
  have e : B α (V J) j = fun u => (-1) * B α (U J) j u := funext fun u => by
    rw [B_minus' hd (data hL j (idx_mem j.2)) (hL.dataU h1 hJ.le).len_pos]; ring
  rw [e, conv_left_mul]; ring

theorem conv_minus_right {i : Species} (hi : i.mem N) (g : ℝ → ℝ) (x : ℝ) :
    conv (B α i (V J)) g x = - conv (B α i (U J)) g x := by
  obtain ⟨h1, hd⟩ := hL.last J hJ.symm
  have e : B α i (V J) = fun u => (-1) * B α i (U J) u := funext fun u => by
    rw [B_minus hd (data hL i (idx_mem hi)) (hL.dataU h1 hJ.le).len_pos]; ring
  rw [e, conv_left_mul]; ring

end Minus

theorem BR_fun_symm (α : ℝ) (i j : ℕ) : B α (U i) (U j) = BR α j i := funext fun x => BR_symm α i j x

/-! ### (7.5) -/

theorem coupledD_U (hL : IsLen α N) (b z : ℝ) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    HasSum (fun j : Sp N => conv (B α (U i) j) (rS N α b z j) x)
      ((U i).a α x - (U i).sg α * TS α b z (U i) x) := by
  refine (hasSum_sp (f := fun j => conv (B α (U i) j) (rS N α b z j) x)).2 ?_
  have h1 := (eqComp hL b z).hasSum_D hL hi hi2 x
  rw [TE_eq hL b z hi hi2] at h1
  unfold Competitor.termD at h1
  have hm : (U i).mem N := ⟨hi, hi2⟩
  refine (congrArg (HasSum · _) (spc_congr (fun j a b => ?_) (fun j a b => ?_))).mpr h1
  · rw [BR_fun_symm]; rfl
  · rw [conv_minus_right hL b hm, BR_fun_symm]
    have : N.toNat = j := by rw [← b]; rfl
    unfold tauE; rw [this]; rfl

/-- (7.5) at every point, for every species: σ_i T_i = a_i - Σ_j B_ij * ρ_j. -/
theorem coupledD (hL : IsLen α N) (b z : ℝ) (i : Sp N) (x : ℝ) :
    HasSum (fun j : Sp N => conv (B α i j) (rS N α b z j) x)
      (i.1.a α x - i.1.sg α * TS α b z i x) := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U i => exact coupledD_U hL b z hi.1 hi.2 x
  | V J =>
    have h1 := (coupledD_U hL b z hi.1 hi.2.le x).neg
    have e1 : (V J).a α x - (V J).sg α * TS α b z (V J) x =
        -((U J).a α x - (U J).sg α * TS α b z (U J) x) := by
      rw [a_minus (hL.last J hi.2.symm).2]
      simp only [sg, TS]; ring
    have e2 : (fun j : Sp N => conv (B α (V J) j) (rS N α b z j) x) =
        fun j : Sp N => - conv (B α (U J) j) (rS N α b z j) x :=
      funext fun j => conv_minus_left hL hi.2 j _ x
    change HasSum (fun j : Sp N => conv (B α (V J) j) (rS N α b z j) x) _
    rw [e1, e2]
    exact h1

/-! ### (7.6) -/

theorem coupledL_U (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {i : ℕ} (hi : 1 ≤ i)
    (hi2 : (i:ℕ∞) ≤ N) (x : ℝ) :
    HasSum (fun j : Sp N => j.1.sg α * conv (B α (U i) j) (RS N α b z j) x)
      (ellS N α b z (U i) x + z * (U i).len α - ampl α b * (U i).a α x) := by
  refine (hasSum_sp (f := fun j => j.sg α * conv (B α (U i) j) (RS N α b z j) x)).2 ?_
  have h1 := hasSum_L hL b hz hi hi2 x
  unfold termL at h1
  rw [ellS_U hL b z hi hi2]
  have hm : (U i).mem N := ⟨hi, hi2⟩
  refine (congrArg (HasSum · _) (spc_congr (fun j a b' => ?_) (fun j a b' => ?_))).mpr h1
  · rw [BR_fun_symm, RS_U hL b z a b']; rfl
  · rw [conv_minus_right hL b' hm, BR_fun_symm, RS_V hL b z a b']
    simp only [sg]; ring

/-- (7.6) at every point, for every species:
ℓ_i = 4πb sin(πα) a_i - z u_i + Σ_j σ_j B_ij * R_j. -/
theorem coupledL (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) (i : Sp N) (x : ℝ) :
    HasSum (fun j : Sp N => j.1.sg α * conv (B α i j) (RS N α b z j) x)
      (ellS N α b z i x + z * i.1.len α - ampl α b * i.1.a α x) := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U i => exact coupledL_U hL b hz hi.1 hi.2 x
  | V J =>
    have h1 := (coupledL_U hL b hz hi.1 hi.2.le x).neg
    have e1 : ellS N α b z (V J) x + z * (V J).len α - ampl α b * (V J).a α x =
        -(ellS N α b z (U J) x + z * (U J).len α - ampl α b * (U J).a α x) := by
      have h2 := ell_sum (α := α) b z hi.2 x
      rw [a_minus (hL.last J hi.2.symm).2, ellS_U hL b z hi.1 hi.2.le, ellS_V hL b z hi.1 hi.2]
      change _ + z * ((row α J).v : ℝ) - _ = -(_ + z * ((row α J).u : ℝ) - _)
      linarith
    have e2 : (fun j : Sp N => j.1.sg α * conv (B α (V J) j) (RS N α b z j) x) =
        fun j : Sp N => - (j.1.sg α * conv (B α (U J) j) (RS N α b z j) x) :=
      funext fun j => by rw [conv_minus_left hL hi.2 j _ x]; ring
    change HasSum (fun j : Sp N => j.1.sg α * conv (B α (V J) j) (RS N α b z j) x) _
    rw [e1, e2]
    exact h1

/-! ### (7.7) -/

/-- (7.7): P = -z/2 + Σ_j σ_j ∫ a_j R_j over all species. -/
theorem coupledP (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    HasSum (fun j : Sp N => j.1.sg α * ∫ x, j.1.a α x * RS N α b z j x) (Pr α b z + z / 2) := by
  refine (hasSum_sp (f := fun j => j.sg α * ∫ x, j.a α x * RS N α b z j x)).2 ?_
  have h1 := hasSum_P hL b hz
  unfold termP at h1
  have key : ∀ (i : Species) (g : ℝ → ℝ), i.sg α * ∫ x, i.a α x * g x = ∫ x, KK (i.wid α) x * g x := by
    intro i g
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [a_eq]
    rw [← mul_assoc, ← mul_assoc, i.sg_sq, one_mul]
  refine (congrArg (HasSum · _) (spc_congr (fun j a b' => ?_) (fun j a b' => ?_))).mpr h1
  · rw [key, RS_U hL b z a b']; rfl
  · rw [key, RS_V hL b z a b']
    have hd := (hL.last j b'.symm).2
    have : (row α j).c = (row α j).A := by unfold Step.d at hd; linarith
    simp only [wid, this]

/-! ### Absolute convergence -/

theorem summable_fin' (hL : IsLen α N) (hN : N ≠ ⊤) (f : Sp N → ℝ) : Summable f :=
  (summable_fin hL hN fun j => if h : j.mem N then f ⟨j, h⟩ else 0).congr fun j =>
    dite_eq_left j.2

/-- The sums in (7.5) converge absolutely in L¹. -/
theorem absD (hL : IsLen α N) (b z : ℝ) (i : Sp N) :
    Summable fun j : Sp N => ∫ x, |conv (B α i j) (rS N α b z j) x| := by
  by_cases hN : N = ⊤
  · subst hN
    obtain ⟨i, hi⟩ := i
    cases i with
    | V i => exact absurd hi.2 (ENat.natCast_ne_top i)
    | U i =>
      refine (summable_sp (f := fun j => ∫ x, |conv (B α (U i) j) (rS ⊤ α b z j) x|)).2 ?_
      rw [spc_top]
      refine ((eqComp hL b z).summable_D hL hi.1).2.1.congr fun j => ?_
      rw [BR_fun_symm]; rfl
  · exact summable_fin' hL hN _

/-- The kernels B_ij are integrable. -/
theorem int_B (hL : IsLen α N) : ∀ i j : Sp N, Integrable (B α i j) := by
  have hU : ∀ {i j : ℕ}, (U i).mem N → (U j).mem N → Integrable (B α (U i) (U j)) :=
    fun hi hj => (ci_BR hL hi.1 hi.2 hj.1 hj.2).int
  have hV : ∀ {i : ℕ} (j : Sp N), (U i).mem N → Integrable (B α (U i) j) := by
    rintro i ⟨j, hj⟩ hi
    cases j with
    | U j => exact hU hi hj
    | V j =>
      obtain ⟨h1, hd⟩ := hL.last j hj.2.symm
      refine (hU hi (j := j) ⟨hj.1, hj.2.le⟩).neg.congr (Eventually.of_forall fun y => ?_)
      exact (B_minus hd (data hL (U i) hi) (hL.dataU h1 hj.2.le).len_pos y).symm
  rintro ⟨i, hi⟩ j
  cases i with
  | U i => exact hV j hi
  | V i =>
    obtain ⟨h1, hd⟩ := hL.last i hi.2.symm
    refine (hV (i := i) j ⟨hi.1, hi.2.le⟩).neg.congr (Eventually.of_forall fun y => ?_)
    exact (B_minus' hd (data hL j (idx_mem j.2)) (hL.dataU h1 hi.2.le).len_pos y).symm

/-- The sums in (7.6) converge absolutely in L^∞. -/
theorem absL (hL : IsLen α N) (b z : ℝ) (i : Sp N) : ∃ M : Sp N → ℝ, Summable M ∧
    ∀ (j : Sp N) x, |j.1.sg α * conv (B α i j) (RS N α b z j) x| ≤ M j := by
  by_cases hN : N = ⊤
  · subst hN
    obtain ⟨i, hi⟩ := i
    cases i with
    | V i => exact absurd hi.2 (ENat.natCast_ne_top i)
    | U i =>
      obtain ⟨M, hM, hM'⟩ := summable_L hL b z hi.1
      refine ⟨fun j => M (spTop.symm j), spTop.symm.summable_iff.2 hM, fun j x => ?_⟩
      obtain ⟨n, rfl⟩ := spTop.surjective j
      have h1 := hM' n x
      change |(U (n+1)).sg α * conv (B α (U i) (U (n+1))) (RS ⊤ α b z (U (n+1))) x| ≤
        M (spTop.symm (spTop n))
      rw [Equiv.symm_apply_apply, BR_fun_symm, RS_U hL b z (by omega) le_top]
      exact h1
  · have hb : ∀ j : Sp N, ∃ C : ℝ, ∀ x, |RS N α b z j x| ≤ C := by
      rintro ⟨j, hj⟩
      cases j with
      | U j => rw [RS_U hL b z hj.1 hj.2]; exact (bm_RU N α b z j).bdd
      | V j => rw [RS_V hL b z hj.1 hj.2]; exact (bm_RV α b z j).bdd
    choose C hC using hb
    refine ⟨fun j => (∫ y, |B α i j y|) * C j, summable_fin' hL hN _, fun j x => ?_⟩
    rw [abs_mul, sg_abs, one_mul]
    refine conv_sup_le' ?_ (hC j) x
    exact int_B hL i j

/-- **Theorem 7.1** for Δ < 1, on finite tables and on the infinite table of an irrational angle,
at every point and for every species, with absolute convergence in L¹, L^∞ and ℝ. -/
theorem thm_7_1 (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    let T := TS α b z
    let ρ := rS N α b z
    let ℓ := fun (i : Species) (x : ℝ) => Real.log ((T i x - ρ i x) / ρ i x)
    let R := fun (i : Species) (x : ℝ) => Real.log (1 + Real.exp (-ℓ i x))
    (∀ i : Sp N, (Summable fun j : Sp N => ∫ x, |conv (B α i j) (ρ j) x|) ∧
      ∀ x, i.1.sg α * T i x = i.1.a α x - ∑' j : Sp N, conv (B α i j) (ρ j) x) ∧
    (∀ i : Sp N, (∃ M : Sp N → ℝ, Summable M ∧
        ∀ (j : Sp N) x, |j.1.sg α * conv (B α i j) (R j) x| ≤ M j) ∧
      ∀ x, ℓ i x = 4 * π * b * Real.sin (π * α) * i.1.a α x - z * i.1.len α +
        ∑' j : Sp N, j.1.sg α * conv (B α i j) (R j) x) ∧
    (Summable fun j : Sp N => |j.1.sg α * ∫ x, j.1.a α x * R j x|) ∧
      Pr α b z = -z / 2 + ∑' j : Sp N, j.1.sg α * ∫ x, j.1.a α x * R j x := by
  refine ⟨fun i => ⟨absD hL b z i, fun x => ?_⟩, fun i => ⟨absL hL b z i, fun x => ?_⟩,
    (coupledP hL b hz).summable.abs, ?_⟩
  · have := (coupledD hL b z i x).tsum_eq
    linarith
  · have := (coupledL hL b hz i x).tsum_eq
    change ellS N α b z i x = ampl α b * i.1.a α x - z * i.1.len α +
      ∑' j : Sp N, j.1.sg α * conv (B α i j) (RS N α b z j) x
    linarith
  · have := (coupledP hL b hz).tsum_eq
    change Pr α b z = -z / 2 + ∑' j : Sp N, j.1.sg α * ∫ x, j.1.a α x * RS N α b z j x
    linarith

#print axioms hasSum_sp
#print axioms absD
#print axioms absL
#print axioms thm_7_1
end XXZ.AnnalsGibbs.TBA.Plane
end
