import XXZ.PhaseThreeFreeArcs
section
-- PhaseThreeFreeArcPermute

/-! The derivatives in §4 require differentiating the intertwining
relation in X=2 cosh η. Extend FcPermuteCycle to a variable η,
using the same joint analyticity as in PhaseThreeFreePaired. -/
noncomputable section
open Matrix Filter Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Cycle
open Step33 Step37 Bethe

variable {η : ℂ}

-- The two-variable version of FcPermuteAnalytic.matrix_analyticAt_of_entries.
private theorem matrix_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ × ℂ → Matrix ι ι ℂ} {z : ℂ × ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  have hf : F = ∑ i, ∑ j, fun t => F t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

-- Joint continuity in η and in the transposition parameter.
-- Adapt FcPermuteCycle.checkedR_analyticAt and FcSitesPermute.exists_swapRadius.
private theorem swap_analytic {L : ℕ} (M : ℕ) (i j : Fin L) (he : sinh η ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => checkedR M i j z.1 z.2) (η,0) := by
  have ha : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh (z.2+z.1)/sinh z.1) (η,0) :=
    (analyticAt_sinh.comp (analyticAt_snd.add analyticAt_fst)).div
      (analyticAt_sinh.comp analyticAt_fst) he
  have hb : AnalyticAt ℂ (fun z : ℂ × ℂ => sinh z.2/sinh z.1) (η,0) :=
    (analyticAt_sinh.comp analyticAt_snd).div (analyticAt_sinh.comp analyticAt_fst) he
  have hn : sinh (0+η) / sinh η ≠ 0 := by simp [he]
  apply matrix_pair
  intro s t
  simp only [checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv hn).mul
  by_cases h : sectorBits s i = sectorBits s j
  · simp only [ite_eq_left h]
    exact ha.mul analyticAt_const
  · simp only [ite_eq_right h]
    exact (hb.mul analyticAt_const).add analyticAt_const

set_option maxHeartbeats 1000000 in
theorem variable_cycle {L : ℕ} (M : ℕ) (p : Fin L) (hη : sinh η ≠ 0)
    (δ : ℂ → Fin L → ℂ) (hδ : ∀ i, AnalyticAt ℂ (fun t => δ t i) 0)
    (h0 : ∀ i, δ 0 i = 0) :
    ∃ U : ℂ × ℂ → Matrix (Sector L M) (Sector L M) ℂ,
      U (η,0) = 1 ∧ AnalyticAt ℂ U (η,0) ∧
      ∀ s : ℂ, sinh s ≠ 0 → ∀ u t,
        inhomogeneousSectorTransfer L M s (fcShiftCycle p (δ t)) u * U (s,t) =
          U (s,t) * inhomogeneousSectorTransfer L M s (δ t) u := by
  suffices go : ∀ m (p : Fin L), L ≤ p.val + m → ∀ (d : ℂ → Fin L → ℂ),
      (∀ i, AnalyticAt ℂ (fun t => d t i) 0) → (∀ i, d 0 i = 0) →
        ∃ U : ℂ × ℂ → Matrix (Sector L M) (Sector L M) ℂ,
          U (η,0) = 1 ∧ AnalyticAt ℂ U (η,0) ∧
          ∀ s : ℂ, sinh s ≠ 0 → ∀ u t,
            inhomogeneousSectorTransfer L M s (fcShiftCycle p (d t)) u * U (s,t) =
              U (s,t) * inhomogeneousSectorTransfer L M s (d t) u from
    go L p (by omega) δ hδ h0
  intro m
  induction m with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp d hd hz
    by_cases h : p.val + 1 < L
    · let q : Fin L := ⟨p.val + 1,h⟩
      have hpq : p.val + 1 = q.val := rfl
      obtain ⟨V,hV0,hV,hT⟩ := ih q (by omega) (fun t => d t ∘ Equiv.swap p q)
        (fun i => hd _) (fun i => hz _)
      let R := fun z : ℂ × ℂ => checkedR M p q z.1 (d z.2 q - d z.2 p)
      have hh : AnalyticAt ℂ (fun z : ℂ × ℂ => (z.1,d z.2 q-d z.2 p)) (η,0) :=
        analyticAt_fst.prod (((hd q).sub (hd p)).comp_of_eq (f:=Prod.snd) analyticAt_snd rfl)
      have hr : AnalyticAt ℂ R (η,0) :=
        AnalyticAt.fun_comp_of_eq
          (g:=fun z : ℂ × ℂ => checkedR M p q z.1 z.2)
          (f:=fun z : ℂ × ℂ => (z.1,d z.2 q-d z.2 p))
          (swap_analytic M p q hη) hh (by simp [hz])
      have hr0 : R (η,0) = 1 := by simp [R,hz,checkedR_zero _ _ _ hη]
      refine ⟨fun z => V z * R z, by simp [hV0,hr0], hV.mul hr, ?_⟩
      intro s hs u t
      rw [fcShiftCycle_step hpq,← Matrix.mul_assoc,hT s hs,Matrix.mul_assoc,
        show inhomogeneousSectorTransfer L M s (d t ∘ Equiv.swap p q) u * R (s,t) =
          R (s,t) * inhomogeneousSectorTransfer L M s (d t) u from
          inhomogeneousSectorTransfer_adjacent M hpq hs (d t) u,Matrix.mul_assoc]
    · have he : p.val + 1 = L := by omega
      refine ⟨fun _ => 1,rfl,analyticAt_const,?_⟩
      intro s _ u t
      rw [fcShiftCycle_last p he,inhomogeneousSectorTransfer_last_sign M p he,
        Matrix.mul_one,Matrix.one_mul]

theorem analytic_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ × ℂ → E} (hf : AnalyticAt ℂ f (0,0)) :
    AnalyticAt ℂ (fun t => deriv (fun z : ℂ => f (t,z)) 0) 0 := by
  have ha : AnalyticAt ℂ (fun t : ℂ => (t,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  have hD : AnalyticAt ℂ (fun t => fderiv ℂ f (t,0) ((0:ℂ),(1:ℂ))) 0 :=
    ((ContinuousLinearMap.apply ℂ E ((0:ℂ),(1:ℂ))).analyticAt _).comp
      (hf.fderiv.comp (f := fun t : ℂ => (t,0)) ha)
  apply hD.congr
  filter_upwards [ha.continuousAt.tendsto.eventually hf.eventually_analyticAt] with t ht
  have hp : HasDerivAt (fun z : ℂ => (t,z)) ((0:ℂ),(1:ℂ)) 0 :=
    (hasDerivAt_const (0:ℂ) t).prodMk (hasDerivAt_id' 0)
  exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun z : ℂ => (t,z)) 0 hp).deriv.symm

theorem transfer_partial {n : ℕ} {v : ℂ → Physical.Path} {θ : ℂ → FcSite n}
    (hη : AnalyticAt ℂ (fun r : ℂ × ℂ => (v r.1).η r.2) (0,0))
    (hu : AnalyticAt ℂ (fun r : ℂ × ℂ => (v r.1).u r.2) (0,0))
    (hθ : AnalyticAt ℂ θ 0) :
    AnalyticAt ℂ (fun t => deriv ((v t).transfer (θ t)) 0) 0 := by
  have hs : AnalyticAt ℂ (fun r : ℂ × ℂ => (v r.1).scale n r.2) (0,0) :=
    ((analyticAt_sinh.comp hη).div (analyticAt_sinh.comp (hu.add hη)) (v 0).nu).pow _
  have ht : AnalyticAt ℂ (fun r : ℂ × ℂ => θ r.1) (0,0) :=
    hθ.comp_of_eq (f:=Prod.fst) analyticAt_fst rfl
  apply analytic_partial (f := fun r => (v r.1).transfer (θ r.1) r.2)
  exact hs.smul (matrix_pair (Physical.entry n hη (v 0).nz ht hu))

end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeArcDeriv

/-! Use the same signed cycling operator before compression, for
the auxiliary transfer and all free transfer derivatives. -/
noncomputable section
open Matrix Polynomial Filter Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion.Arc
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

def T (t : ℂ) (j : Fin n) := (M.path (along a t) j).transfer (H.θ t) 0
def D (t : ℂ) (j : Fin n) := deriv ((M.path (along a t) j).transfer (H.θ t)) 0
def K (t : ℂ) := q.path.defect (H.θ t) (F.singlePoly i)

theorem analytic_D (j : Fin n) : AnalyticAt ℂ (fun t => H.D t j) 0 :=
  Cycle.transfer_partial (v:=fun t => M.path (along a t) j)
    (pair_analytic (M:=M) (a:=a) hn j).1 (pair_analytic (M:=M) (a:=a) hn j).2 H.analytic

structure CycleMap where
  U : ℂ → FcMat n
  V : ℂ → FcMat n
  base : U 0 = 1
  analytic : AnalyticAt ℂ U 0
  auxiliary : ∀ᶠ t in 𝓝 (0:ℂ), H.K (ζ*t) * U t = U t * H.K t
  derivative : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j,
    H.D (ζ*t) j * U t + H.T (ζ*t) j * V t = V t * H.T t j + U t * H.D t j

set_option maxHeartbeats 900000 in
theorem cycleMap_exists (hζ : IsPrimitiveRoot ζ (2*(2*n))) : Nonempty H.CycleMap := by
  let b : Fin (2*n) := ⟨0,by omega⟩
  obtain ⟨U,hu,ha,he⟩ := Cycle.variable_cycle n b q.path.nz H.θ
    (analyticAt_pi_iff.mp H.analytic) (fun j => by simp [H.zero])
  let y := fun t : ℂ => (q.path.η 0,t)
  let W := fun t x : ℂ => U (q.path.η x,t)
  have hy : AnalyticAt ℂ y 0 := analyticAt_const.prod analyticAt_id
  have hd : ∀ᶠ t in 𝓝 (0:ℂ), DifferentiableAt ℂ (W t) 0 := by
    have hv : ∀ᶠ t in 𝓝 (0:ℂ), AnalyticAt ℂ U (q.path.η 0,t) :=
      hy.continuousAt.tendsto.eventually ha.eventually_analyticAt
    filter_upwards [hv] with t ht
    exact (ht.comp (f:=fun x => (q.path.η x,t))
      (q.path.hη.prod analyticAt_const)).differentiableAt
  refine ⟨⟨fun t => W t 0,fun t => deriv (W t) 0,hu,ha.comp (f:=y) hy,?_,?_⟩⟩
  · filter_upwards [H.cycle] with t ht
    have eq : q.path.total (H.θ (ζ*t)) 0 = q.path.total (H.θ t) 0 := by
      simp only [ht,Physical.Path.total,Physical.Path.A,Physical.Path.D,
        Fusion.numeratorA,Fusion.numeratorD,sitePower_cycle]
    have e := he _ q.path.nz (q.path.u 0) t
    rw [K,K,Physical.Path.defect,Physical.Path.defect,eq,ht]
    simp only [Physical.Path.transfer,W,Matrix.sub_mul,Matrix.mul_sub,smul_mul_assoc,
      mul_smul_comm,Matrix.mul_one,Matrix.one_mul,e,b]
  filter_upwards [H.cycle,hd] with t ht hdt j
  let P := (M.path (along a (ζ*t)) j).transfer (H.θ (ζ*t))
  let Q := (M.path (along a t) j).transfer (H.θ t)
  have hP : DifferentiableAt ℂ P 0 := ((M.path _ j).transfer_analytic _).differentiableAt
  have hQ : DifferentiableAt ℂ Q 0 := ((M.path _ j).transfer_analytic _).differentiableAt
  have eq : P * W t =ᶠ[𝓝 (0:ℂ)] W t * Q := by
    have hu : along a (ζ*t) = along a t := by rw [along,mul_pow,hζ.pow_eq_one,one_mul];rfl
    filter_upwards [(analyticAt_sinh.comp q.path.hη).continuousAt.eventually_ne q.path.nz]
      with x hx
    simp only [P,Q,W,Pi.mul_apply,hu,ht,Physical.Path.transfer,path,M.η,
      smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun B => (M.v (along a t) (mode p j)).scale n x • B)
      (he _ hx _ t)
  exact (hP.hasDerivAt.mul hdt.hasDerivAt).deriv.symm.trans
    (eq.deriv_eq.trans (hdt.hasDerivAt.mul hQ.hasDerivAt).deriv)

end XXZ.Step60.Free.FreeFrame.Motion.Arc
end
end
section
-- PhaseThreeFreeArcCompress

/-! Intertwining of compressed derivatives. A left and right
eigenspace at X=0 suffices: differentiating the common cycling
relation introduces two terms which vanish upon compression. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Cycle
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem compressed_analytic {L : ℂ → Matrix κ ι ℂ} {R : ℂ → Matrix ι κ ℂ}
    {B : ℂ → Matrix ι ι ℂ} (hL : AnalyticAt ℂ L 0) (hB : AnalyticAt ℂ B 0)
    (hR : AnalyticAt ℂ R 0) : AnalyticAt ℂ (fun t => L t * B t * R t) 0 := by
  apply Bethe.matrix_analyticAt_of_entries
  intro i j
  simp only [Matrix.mul_apply]
  refine Finset.univ.analyticAt_fun_sum fun k _ => AnalyticAt.mul ?_
    (((Matrix.entryLinearMap ℂ ℂ k j).toContinuousLinearMap.analyticAt _).comp hR)
  refine Finset.univ.analyticAt_fun_sum fun l _ => AnalyticAt.mul
    (((Matrix.entryLinearMap ℂ ℂ i l).toContinuousLinearMap.analyticAt _).comp hL)
    (((Matrix.entryLinearMap ℂ ℂ l k).toContinuousLinearMap.analyticAt _).comp hB)

variable {K T D K' T' D' U V : Matrix ι ι ℂ}
  {R R' : Matrix ι κ ℂ} {L L' : Matrix κ ι ℂ}

structure Eigen (K : Matrix ι ι ℂ) (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ) : Prop where
  regular : IsUnit (K+R*L).det
  left : L * K = 0
  right : K * R = 0
  normalized : L * R = 1

theorem Eigen.unique_right (h : Eigen K L R) {X : Matrix ι κ ℂ} (hx : K * X = 0) :
    R * (L * X) = X := by
  have hR : (K+R*L) * R = R := by
    rw [Matrix.add_mul,h.right,Matrix.mul_assoc,h.normalized,Matrix.mul_one,zero_add]
  have hX : (K+R*L) * X = R * (L * X) := by
    rw [Matrix.add_mul,hx,zero_add,Matrix.mul_assoc]
  rw [← Matrix.nonsing_inv_mul_cancel_left _ R h.regular,hR,Matrix.mul_assoc,
    ←hX,Matrix.nonsing_inv_mul_cancel_left _ X h.regular]

theorem Eigen.unique_left (h : Eigen K L R) {X : Matrix κ ι ℂ} (hx : X * K = 0) :
    X * R * L = X := by
  have he : X * R * L * (K + R * L) = X * (K + R * L) := by
    rw [Matrix.mul_add,Matrix.mul_assoc _ L K,h.left,Matrix.mul_zero,zero_add,
      ←Matrix.mul_assoc,Matrix.mul_assoc _ L R,h.normalized,Matrix.mul_one,
      Matrix.mul_add,hx,zero_add,Matrix.mul_assoc]
  exact (Matrix.mul_nonsing_inv_cancel_right _ (X * R * L) h.regular).symm.trans
    ((congrArg (fun Y => Y * (K+R*L)⁻¹) he).trans
    (Matrix.mul_nonsing_inv_cancel_right _ X h.regular))

theorem compress (h : Eigen K L R) (h' : Eigen K' L' R')
    (hk : K' * U = U * K) (ht : T * R = 0) (ht' : L' * T' = 0)
    (hd : D' * U + T' * V = V * T + U * D) :
    L' * D' * R' * (L' * U * R) = L' * U * R * (L * D * R) := by
  have hR : R' * (L' * (U * R)) = U * R :=
    h'.unique_right (by rw [←Matrix.mul_assoc,hk,Matrix.mul_assoc,h.right,Matrix.mul_zero])
  have hL : L' * U * R * L = L' * U :=
    h.unique_left (by rw [Matrix.mul_assoc,←hk,←Matrix.mul_assoc,h'.left,Matrix.zero_mul])
  have e := congrArg (fun B => L' * B * R) hd
  simp only [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_assoc,ht',Matrix.zero_mul,add_zero] at e
  rw [Matrix.mul_assoc (L' * V) T,ht,Matrix.mul_zero,zero_add] at e
  rw [Matrix.mul_assoc (L' * D'),Matrix.mul_assoc L' U R,hR,
    ←Matrix.mul_assoc,←Matrix.mul_assoc _ (L * D),←Matrix.mul_assoc _ L,←Matrix.mul_assoc L' U,hL]
  exact e

end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeArcKernel

/-! Step 60 free point §4. The analytic left and right frames
are now used only at X=0. All first derivative and cycling
requirements are conclusions. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}

namespace FreeFrame.Motion.Arc
variable {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

structure Bases where
  L : ℂ → Matrix (F.Row i) (Word n) ℂ
  R : ℂ → Matrix (Word n) (F.Row i) ℂ
  left : AnalyticAt ℂ L 0
  right : AnalyticAt ℂ R 0
  originL : L 0 = F.leftFrame i
  originR : R 0 = F.rightFrame i
  kernel : ∀ᶠ t in 𝓝 (0:ℂ),
    L t * H.K t = 0 ∧ H.K t * R t = 0 ∧ L t * R t = 1
  vanish : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j ∈ F.freeSet i,
    L t * H.T t j = 0 ∧ H.T t j * R t = 0

namespace Bases
variable {H} (B : H.Bases)

theorem regular {R : ℂ → Matrix (Word n) (F.Row i) ℂ}
    (ha : AnalyticAt ℂ R 0) (hr : R 0 = F.rightFrame i) :
    ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (H.K t + R t * B.L t).det := by
  have hc : ContinuousAt H.K 0 :=
    (q.path.continuous_defect n (F.singlePoly i)).continuousAt.comp H.analytic.continuousAt
  have hm' : Continuous (fun Z : Matrix (Word n) (F.Row i) ℂ × Matrix (F.Row i) (Word n) ℂ =>
      Z.1 * Z.2) := continuous_fst.matrix_mul continuous_snd
  have hm : ContinuousAt (fun t => H.K t + R t * B.L t) 0 :=
    hc.add (hm'.continuousAt.comp (f:=fun t => (R t,B.L t))
      (ha.continuousAt.prodMk B.left.continuousAt))
  have he := (continuous_id.matrix_det : Continuous (Matrix.det : FcMat n → ℂ)).continuousAt.comp hm
  have hu : (H.K 0 + R 0 * B.L 0).det ≠ 0 := by
    rw [K,H.zero,hr,B.originL]
    exact isUnit_iff_ne_zero.mp (F.shifted_unit i q)
  exact (he.tendsto.eventually_ne hu).mono fun _ h => isUnit_iff_ne_zero.mpr h

theorem eigen : ∀ᶠ t in 𝓝 (0:ℂ), Cycle.Eigen (H.K t) (B.L t) (B.R t) := by
  filter_upwards [B.kernel,B.regular B.right B.originR] with t ht hu
  exact ⟨hu,ht.1,ht.2.1,ht.2.2⟩

theorem compression : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, H.compressed B.L t j = B.L t * H.D t j * B.R t := by
  filter_upwards [B.kernel,B.regular (R:=fun _ => F.rightFrame i) analyticAt_const rfl] with t ht hu
  have h : (H.K t + F.rightFrame i * B.L t) * B.R t = F.rightFrame i := by
    rw [Matrix.add_mul,ht.2.1,zero_add,Matrix.mul_assoc,ht.2.2,Matrix.mul_one]
  have hr : F.movingRight i q (H.θ t) (B.L t) = B.R t := by
    change (H.K t + F.rightFrame i * B.L t)⁻¹ * F.rightFrame i = _
    exact (congrArg (fun Y : Matrix (Word n) (F.Row i) ℂ => (H.K t + F.rightFrame i * B.L t)⁻¹ * Y) h.symm).trans
      (Matrix.nonsing_inv_mul_cancel_left _ _ hu)
  intro j
  rw [compressed,hr]
  rfl

theorem frame (B : H.Bases) (hζ : IsPrimitiveRoot ζ (2*(2*n))) : Nonempty H.Frame := by
  obtain ⟨Y⟩ := H.cycleMap_exists hζ
  have ha : AnalyticAt ℂ (fun t : ℂ => ζ*t) 0 :=
    (analyticAt_const (v:=ζ)).mul analyticAt_id
  have hh : Tendsto (fun t : ℂ => ζ*t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ha.continuousAt.tendsto
  refine ⟨⟨B.L,fun t => B.L (ζ*t) * Y.U t * B.R t,B.originL,B.left.continuousAt,?_,?_,
    B.vanish.mono (fun _ h j hj => (h j hj).1),?_,?_⟩⟩
  · rw [mul_zero,Y.base,Matrix.mul_one]
    exact B.kernel.self_of_nhds.2.2
  · exact Cycle.compressed_analytic (B.left.comp_of_eq ha (mul_zero ζ)) Y.analytic B.right
  · intro j _
    exact (Cycle.compressed_analytic B.left (H.analytic_D j) B.right).congr
      (B.compression.mono fun _ h => (h j).symm)
  filter_upwards [B.compression,hh.eventually B.compression,B.eigen,hh.eventually B.eigen,
    B.vanish,hh.eventually B.vanish,Y.auxiliary,Y.derivative] with t ht ht' he he' hv hv' hk hd
  intro j hj
  rw [ht',ht]
  exact Cycle.compress he he' hk (hv j hj).2 (hv' j hj).1 (hd j)

end Bases
end FreeFrame.Motion.Arc

def KernelsAt (n : ℕ) : Prop :=
  ∃ (Y : MovingFamily n) (hn : 0 < n), ∀ i, 0 < Y.F.doublesCount i →
    ∀ a : Y.F.Params i, FreeFrame.Motion.Arc.OnCurve Y.F i Y.q a →
      ∃ (ζ : ℂ) (_ : IsPrimitiveRoot ζ (2*(2*n))) (H : (Y.M i).Arc a hn ζ), Nonempty H.Bases

theorem KernelsAt.arcs (h : KernelsAt n) : ArcsAt n := by
  obtain ⟨Y,hn,h⟩ := h
  refine ⟨Y,hn,fun i hi a ha => ?_⟩
  obtain ⟨ζ,hζ,H,⟨B⟩⟩ := h i hi a ha
  exact ⟨ζ,hζ,H,B.frame hζ⟩

theorem kernels_testProducts (h : ∀ᶠ n in atTop, KernelsAt n) : TestProducts :=
  arcs_testProducts (h.mono fun _ hn => hn.arcs)

end XXZ.Step60.Free
end
end
