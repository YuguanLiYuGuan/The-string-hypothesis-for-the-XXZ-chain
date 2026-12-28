import AnnalsGibbs.FactorAction

/-! A concrete periodic family with independent complex site parameters
and twist. The origin in η has distinct real sites and twist 2. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 950000
variable {L M : ℕ}

abbrev Parameters (L : ℕ) := ℂ × (Fin L → ℂ) × ℂ

def initial (L : ℕ) : Parameters L := (0,fun i => i.val,2)

def family (l : List (Fin L)) : Chain (Parameters L) L :=
  ⟨Prod.fst,fun p => p.2.1,l,false,fun _ => 1⟩

theorem shifts (p : Parameters L) (j : Fin L) :
    AnalyticAt ℂ (fun z : Parameters L => z.2.1 j) p :=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin L => ℂ) j).analyticAt _ |>.comp
    (analyticAt_fst.comp analyticAt_snd)

theorem twist_analytic (p : Parameters L) : AnalyticAt ℂ (fun z : Parameters L => z.2.2) p :=
  analyticAt_snd.comp analyticAt_snd

variable {l : List (Fin L)}

theorem parameters (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    (family l).Conditions (initial L) := by
  refine ⟨hall,hl,rfl,analyticAt_fst,?_,shifts _,?_,by simp [family],
    fun _ => ⟨continuousAt_const,one_ne_zero⟩,fun _ => ⟨continuousAt_const,one_ne_zero⟩⟩
  · have ht : Tendsto (fun r : ℝ => (Complex.ofReal r,(initial L).2)) (𝓝[≠] 0)
        (𝓝 (initial L)) := by
      have hc : Continuous (fun r : ℝ => (Complex.ofReal r,(initial L).2)) :=
        continuous_ofReal.prodMk continuous_const
      simpa [initial] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    intro h
    obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 from self_mem_nhdsWithin).and
      (ht.eventually h)).exists
    exact he (Step61.Site.Fusion.sinh_off (by simpa [family] using hr))
  intro i j hij
  apply Step61.Site.Fusion.sinh_off
  simp only [family,initial,sub_re,natCast_re]
  exact sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from fun e => hij (Fin.ext e.symm)))

theorem boundaries (l : List (Fin L)) :
    Chain.Boundary (family l) (initial L) (fun _ => 1) (fun p => p.1.2.2) := by
  refine ⟨fun _ => analyticAt_const,fun i => (twist_analytic (initial L)).comp
    (f:=fun p : Parameters L × ℂ => p.1) (x:=(initial L,(family l).θ (initial L) i)) analyticAt_fst,
    fun _ => one_ne_zero, fun _ => two_ne_zero,fun _ => ?_⟩
  change (1:ℂ) ≠ 2
  norm_num

def actualData (M : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    Data (fun p : Parameters L => equation M p.1 p.2.1 p.2.2)
      (fun p => transfer M l p.1 p.2.1 p.2.2) (initial L) :=
  Chain.betheData (parameters hl hall) (boundaries l)
    (action_periodic M (parameters hl hall) rfl rfl (fun p => p.2.2)).onShell

theorem periodic_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∀ᶠ p in 𝓝 (initial L), sinh p.1 ≠ 0 →
      BetheBasis (equation M p.1 p.2.1 p.2.2) (transfer M l p.1 p.2.1 p.2.2) :=
  (actualData M hl hall).basis

theorem common_open (M : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∃ p : Parameters L, ∀ᶠ q in 𝓝 p,
      BetheBasis (equation M q.1 q.2.1 q.2.2) (transfer M l q.1 q.2.1 q.2.2) := by
  obtain ⟨p,_,hp⟩ := (actualData M hl hall).open_basis (U:=Set.univ) univ_mem
  exact ⟨p,hp⟩

#print axioms shifts
#print axioms twist_analytic
#print axioms parameters
#print axioms boundaries
#print axioms actualData
#print axioms periodic_basis
#print axioms common_open
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
