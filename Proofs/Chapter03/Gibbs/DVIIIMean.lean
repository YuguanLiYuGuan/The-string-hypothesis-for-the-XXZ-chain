import AnnalsGibbs.DVIIIModel

/-! Propagate positivity from the centre as in PhaseFourSiteStripConnected and apply the norm comparison in CollapseMean. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open Metric PassNorm ScalarQuotient
variable {T : Type} [TopologicalSpace T] {a x t : ℝ}

section
variable {η v : T → ℂ} {Q : T → EndSpace M → ℝ}

theorem propagate [PreconnectedSpace T] (h : ∀ t, Conservation (η t) (v t) (Q t))
    (hp : ∀ t, Regular M (η t)) (hv : ∀ t, Shifts (η t) (v t))
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2))
    (hQ : ∀ t (c : ℂ) (G : EndSpace M), Q t (c • G) = ‖c‖^2*Q t G)
    (s : T) (hs : ∀ G, 0 ≤ Q s G) (t : T) : ∀ G, 0 ≤ Q t G := by
  let A := {a : T | ∀ G, 0 ≤ Q a G}
  have h₁ : IsClosed A := by
    rw [show A = ⋂ G, {a : T | 0 ≤ Q a G} by ext; simp [A]]
    exact isClosed_iInter fun G => isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk (continuous_const (y:=G))))
  have h₂ : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have hg : ∀ᶠ b in 𝓝 a, ∀ G ∈ sphere (0:EndSpace M) 1, 0 < Q b G := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
      intro G hG
      have hn : G ≠ 0 := by intro e; simp [e] at hG
      exact (isOpen_lt (continuous_const (y:=(0:ℝ))) hc).eventually_mem
        (show (a,G) ∈ {z : T × EndSpace M | 0 < Q z.1 z.2} from
          positive (h a) (fun j hj hk => hp a j hj (by omega)) (hv a) ha hn)
    exact hg.mono fun b hb => of_sphere (hQ b) (fun G hG => (hb G hG).le)
  have ha : A = Set.univ := IsClopen.eq_univ ⟨h₁,h₂⟩ ⟨s,hs⟩
  change t ∈ A
  rw [ha]
  exact Set.mem_univ _

end

variable {α u y : T → ℝ}

theorem den_cont (ha : Continuous α) (h : ∀ z, 0 < α z) (M k : ℕ) :
    Continuous fun z => den M (α z) k := by
  apply continuous_finsetProd
  intro j _
  apply Continuous.div
  · fun_prop
  · fun_prop
  intro z
  exact Real.sinh_ne_zero.mpr (mul_ne_zero (by positivity) (h z).ne')

theorem value_cont (M : ℕ) (ha : Continuous α) (hy : Continuous y) (h : ∀ z, |y z| < α z) :
    Continuous fun q : T × EndSpace M => value M (α q.1) (y q.1) q.2 :=
  form_continuous (B:=fun z => matrix M M (α z) (y z)) (d:=fun z => den M (α z))
    (matrix_continuous M (continuous_ofReal.comp ha) (continuous_ofReal.comp hy))
    (fun k _ => den_cont ha (fun z => (abs_nonneg _).trans_lt (h z)) M k)
    (fun z => rad_unit M (h z)) (fun z _ hk => den_pos ((abs_nonneg _).trans_lt (h z)) hk)

theorem value_zero (M : ℕ) (ha : 0 < a) : ∀ G, 0 ≤ value M a 0 G := by
  have h0 := rad_unit M (show |(0:ℝ)| < a by simpa using ha)
  rw [ofReal_zero] at h0
  intro G
  rw [value,ofReal_zero]
  exact Sine.form_center (reg M ha) (show 0 < (a:ℂ).re from ha) h0 (bal M ha).positive G

theorem along [PreconnectedSpace T] (M : ℕ) (hy : Continuous y)
    (ht : ∀ z, |y z| < a) (hx : Real.sin (x/2) ≠ 0)
    (s : T) (hs : y s = 0) (e : T) : ∀ G, 0 ≤ value M a (y e) G := by
  have ha := (abs_nonneg _).trans_lt (ht s)
  have h0 : ∀ G, 0 ≤ value M a (y s) G := by rw [hs]; exact value_zero M ha
  refine propagate (η:=fun _ : T => (a:ℂ)) (v:=fun z => pt M a x (y z))
    (Q:=fun z => value M a (y z)) ?_ ?_ ?_ ?_ ?_ s h0 e
  · exact fun z => conserved M (ht z) hx
  · exact fun _ => reg M ha
  · exact fun z => pt_shifts M a (y z) hx
  · exact value_cont (α:=fun _ : T => a) (y:=y) M continuous_const hy ht
  · exact fun z => form_smul (den M a) (matrix M M a (y z))

theorem value_nonneg (M : ℕ) (ht : |t| < a) (hx : Real.sin (x/2) ≠ 0) :
    ∀ G, 0 ≤ value M a t G := by
  have ha := (abs_nonneg _).trans_lt ht
  let U := Set.Ioo (-a) a
  let s : U := ⟨0,neg_neg_of_pos ha,ha⟩
  let e : U := ⟨t,abs_lt.mp ht⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hh : ∀ z : U, |z.val| < a := fun z => abs_lt.mpr z.property
  exact along M continuous_subtype_val hh hx s rfl e

theorem value_pos (M : ℕ) (ht : |t| < a) (hx : Real.sin (x/2) ≠ 0) :
    ∀ G, G ≠ 0 → 0 < value M a t G :=
  fun _ hg => positive (conserved M ht hx)
    (fun j hj hk => reg M ((abs_nonneg _).trans_lt ht) j hj (by omega))
    (pt_shifts _ _ _ hx) (value_nonneg M ht hx) hg

theorem strict_pt (M : ℕ) (ht : |t| < a) (hx : Real.sin (x/2) ≠ 0) :
    ∀ G : EndSpace M, G ≠ 0 → G.trace = 0 →
      paths a (pt M a x t) (value M a t) (3*M) G <
        factor M a (pt M a x t) ^ (3*M) * value M a t G :=
  fun _ hg htr => strict (conserved M ht hx)
    (fun j hj hk => reg M ((abs_nonneg _).trans_lt ht) j hj (by omega))
    (pt_shifts _ _ _ hx) hg htr

variable {m : ℕ}

theorem local_sq (hm : 0 < m) {T : Type} [TopologicalSpace T] {α u y : T → ℝ}
    (ha : Continuous α) (hu : Continuous u) (hy : Continuous y)
    (h : ∀ z, |y z| < α z) (hx : ∀ z, Real.sin (u z/2) ≠ 0) (s : T) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord m),
      meanSq (ScalarQuotient.entry m ((α z:ℂ)) (pt m (α z) (u z) (y z)) p i j)
        ≤ B * Real.exp (-γ*n) := by
  let Q (z : T) := value m (α z) (y z)
  let η (z : T) := (α z:ℂ)
  let v (z : T) := pt m (α z) (u z) (y z)
  have hη : Continuous η := by unfold η;fun_prop
  have hv : Continuous v := by unfold v pt;fun_prop
  have hc := value_cont m ha hy h
  have hQ : ∀ z (c : ℂ) G, Q z (c • G) = ‖c‖^2*Q z G := fun _ => form_smul _ _
  obtain ⟨C,hC,hnear⟩ := field_near Q s hc hQ (value_pos m (h s) (hx s))
  have hs := h s
  obtain ⟨r,hr,hr',he⟩ := near_ratio hη hv hc hQ
    (strict_pt m hs (hx s))
  obtain ⟨B,γ,hB,hγ,hg⟩ := geometric_blocks (N:=3*m) hr hr' (by omega)
  obtain ⟨D,hD,hd⟩ := bound_units (Q:=Q) hc s
  refine ⟨(4*C+1)*D*B,γ,by positivity,hγ,?_⟩
  filter_upwards [hnear,he,hd] with z hz hb hunit n p i j
  have hf := (pt_shifts m (α z) (y z) (hx z)).factor_pos m
  have hw := (conserved m (h z) (hx z)).blocks hm hr hb n (residue (unit j)) (residue_trace _)
  refine (entry_bound hz p i j).trans ?_
  apply (div_le_iff₀ (pow_pos hf n)).mpr
  have ht := hw.trans (mul_le_mul_of_nonneg_left (hunit j)
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hf.le _)))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg n) (pow_nonneg hf.le _)) hD.le)
  refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 4*C)).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans_eq ?_
  change _ = _ * (factor m (η z) (v z))^n
  ring

#print axioms propagate
#print axioms den_cont
#print axioms value_cont
#print axioms value_zero
#print axioms along
#print axioms value_nonneg
#print axioms value_pos
#print axioms strict_pt
#print axioms local_sq
end XXZ.AnnalsGibbs.Product.Sine
end