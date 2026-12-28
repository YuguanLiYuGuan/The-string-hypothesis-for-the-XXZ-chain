import AnnalsGibbs.DVIIIRatStrip

/-! Propagation from the centre and strict block contraction at any point inside the rational strip. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Metric
open Step61.Site.Fusion.Spin (of_sphere)
open Step61.Site.Fusion.Spin.MetricForm (form_smul)
variable {T : Type} [TopologicalSpace T] {x t : ℝ}

section
variable {η v : T → ℂ} {Q : T → EndSpace M → ℝ}

theorem propagate [PreconnectedSpace T] (h : ∀ t, Conservation (η t) (v t) (Q t))
    (hp : ∀ t, ∀ j, 0 < j → j ≤ M → p (η t) j ≠ 0) (hv : ∀ t, Shifts (η t) (v t))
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
          positive (h a) (hp a) (hv a) ha hn)
    exact hg.mono fun b hb => of_sphere (hQ b) (fun G hG => (hb G hG).le)
  have ha : A = Set.univ := IsClopen.eq_univ ⟨h₁,h₂⟩ ⟨s,hs⟩
  change t ∈ A
  rw [ha]
  exact Set.mem_univ _

end

variable {y : T → ℝ}

theorem along [PreconnectedSpace T] (M : ℕ) (hy : Continuous y)
    (ht : ∀ z, |y z| < 1) (hx : x ≠ 0)
    (s : T) (hs : y s = 0) (e : T) : ∀ G, 0 ≤ value M (y e) G := by
  have h0 : ∀ G, 0 ≤ value M (y s) G := by rw [hs,value_zero]; exact hs_nonneg M
  refine propagate (η:=fun _ : T => I) (v:=fun z => pt M x (y z))
    (Q:=fun z => value M (y z)) ?_ ?_ ?_ ?_ ?_ s h0 e
  · exact fun z => conserved M (ht z) hx
  · exact fun _ j hj _ => p_ne j hj
  · exact fun z => pt_shifts M (y z) hx
  · exact value_cont (y:=y) M hy ht
  · exact fun z => form_smul (den M) (restricted M 0 (y z * I))

theorem value_nonneg (M : ℕ) (ht : |t| < 1) (hx : x ≠ 0) :
    ∀ G, 0 ≤ value M t G := by
  let U := Set.Ioo (-1:ℝ) 1
  let s : U := ⟨0,by norm_num,one_pos⟩
  let e : U := ⟨t,abs_lt.mp ht⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hh : ∀ z : U, |z.val| < 1 := fun z => abs_lt.mpr z.property
  exact along M continuous_subtype_val hh hx s rfl e

theorem value_positive (M : ℕ) (ht : |t| < 1) (hx : x ≠ 0) :
    ∀ G, G ≠ 0 → 0 < value M t G :=
  fun _ hg => positive (conserved M ht hx) (fun j hj _ => p_ne j hj)
    (pt_shifts M t hx) (value_nonneg M ht hx) hg

theorem strict_pt (M : ℕ) (ht : |t| < 1) (hx : x ≠ 0) :
    ∀ G : EndSpace M, G ≠ 0 → G.trace = 0 →
      paths I (pt M x t) (value M t) (3*M) G <
        factor M I (pt M x t) ^ (3*M) * value M t G :=
  fun _ hg htr => strict (conserved M ht hx) (fun j hj _ => p_ne j hj)
    (pt_shifts M t hx) hg htr

#print axioms propagate
#print axioms along
#print axioms value_nonneg
#print axioms value_positive
#print axioms strict_pt
end XXZ.AnnalsGibbs.Product.Rational
end