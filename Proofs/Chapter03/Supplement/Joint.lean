import AFBlock
import Bridge.StepsColFusion

/- annals_final 3.10(ii), common displacement neighbourhood. -/
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1900000
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (slot inc Space)
open StringsIX.QtmClose.Expansion
open AxisPair ExtraAxis
open Column (Qs Qs_add Qs_zero)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

open ExtraPair (lastFirst)
variable {W : Q.Weights} {z : ℝ} {n m : ℕ} {u : ℂ}

/-- Removed factors are nonzero off a discrete set, even when they
have common zeros. Use the vacuum of a shorter collection of spins. -/
theorem rem_codiscrete (hw : W.s W.η ≠ 0) (d : Fin n → ℕ) (ζ δ : Variables n) (D : ℕ) :
    ∀ᶠ y in codiscrete ℂ, (∏ i, Column.rem (phi W) W.η (d i+1) D (ζ i-y) (δ i)) ≠ 0 := by
  let t := fun i => d i+1-D
  have h := vacuum_nonzero hw (expand (mult t) W.η (centers W.η ζ δ)) (blocks (mult t) (pairs n)) 0
  filter_upwards [h] with y hy
  rw [sub_zero,vacuum_blocks] at hy
  exact hy

theorem moving_reduction (hW : Physical W) (hw : W.s W.η ≠ 0)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (ζ : Variables n) (z : ℝ)
    (δ : Variables n → Variables n) (w : Variables n → Vector (mult d))
    (U : Set (Variables n)) (hδ : AnalyticOnNhd ℂ δ U) (hvec : AnalyticOnNhd ℂ w U) (l : ℕ) :
    ∃ g : Variables n × ℂ → ℂ, AnalyticOnNhd ℂ g (U ×ˢ Set.univ) ∧ ∀ lam y,
      (pairFrame d W.η ζ (δ lam) (w lam)).q W z (l+1) y =
        g (lam,y) * ∏ i, Column.rem (phi W) W.η (d i+1) (l+1) (ζ i-y) (δ lam i) := by
  have h1 : ∀ j, AnalyticOnNhd ℂ (fun p : Variables n × ℂ => centers W.η ζ (δ p.1) j)
      (U ×ˢ Set.univ) := fun j p hp =>
    (centers_analytic W.η ζ (δ p.1) j).comp (f := fun p : Variables n × ℂ => δ p.1) (x := p)
      ((hδ p.1 hp.1).comp (f := Prod.fst) (x := p) analyticAt_fst)
  have h2 : ∀ X, AnalyticOnNhd ℂ (fun p : Variables n × ℂ => w p.1 X) (U ×ˢ Set.univ) :=
    fun X p hp => (analyticAt_pi_iff.mp (hvec p.1 hp.1) X).comp (f := Prod.fst) (x := p) analyticAt_fst
  obtain ⟨g,hg,he⟩ := column_joint (mult d) hW hw (fun i => hd i.1) l z
    (fun p : Variables n × ℂ => centers W.η ζ (δ p.1)) Prod.snd (fun p => w p.1) h1
    (fun _ _ => analyticAt_snd) h2 (pairs n) (unpack (mult d) (distinguished d))
  refine ⟨g,hg,fun lam y => ?_⟩
  rw [Frame.succ]
  refine (he (lam,y)).trans (congrArg (g (lam,y) * ·) ?_)
  rw [pairs_two d ζ (δ lam) (phi W) W.η (· - l) y]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Column.rem
  rw [Nat.add_sub_add_right]

def JointReduced {N : ℕ} (U : Set (Variables N)) (Tr : ℕ → Variables N → ℂ → ℂ) : Prop :=
  ∀ D, 1 ≤ D → AnalyticOnNhd ℂ (fun p : Variables N × ℂ => Tr D p.1 p.2) (U ×ˢ Set.univ)

theorem extra_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : 1 ≤ m) (A : PairLine W n m z u)
    {U : Set (Variables (n+1))}
    (hf : ColFusion W z (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A)
      (fun lam => A.value (lastFirst n lam))) :
    ∃ V ∈ 𝓝 (0 : Variables (n+1)), V ⊆ U ∧ JointReduced V (extraR A) := by
  have hh : ∀ᶠ lam in 𝓝 (0 : Variables (n+1)), AnalyticAt ℂ A.w (lastFirst n lam) :=
    ((lastFirst n).continuous.tendsto' 0 0 (map_zero _)).eventually A.analytic.eventually_analyticAt
  obtain ⟨V,hsub,hop,h0⟩ := mem_nhds_iff.mp (inter_mem hf.nhds hh)
  refine ⟨V,hop.mem_nhds h0,fun a ha => (hsub ha).1,?_⟩
  rintro (_|l) hD
  · omega
  obtain ⟨g,hg,he⟩ := moving_reduction hW hw (Extra.size n m) (Extra.positive n hm) (Extra.center n u) z
    (lastFirst n) (fun lam => A.w (lastFirst n lam)) V (fun _ _ => (lastFirst n).analyticAt _)
    (fun lam hl => ((hsub hl).2).comp (f := lastFirst n) (x := lam) ((lastFirst n).analyticAt _)) l
  have eq (lam : Variables (n+1)) (hl : lam ∈ V) (y : ℂ) : extraR A (l+1) lam y = g (lam,y) := by
    obtain ⟨hd, hr⟩ := hf.reduced lam (hsub hl).1 (l+1) hD
    have dg : Differentiable ℂ (fun a => g (lam,a)) := fun a =>
      ((hg (lam,a) ⟨hl,Set.mem_univ _⟩).comp (x := a) (f := fun a => (lam,a))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    refine cancel hd.continuous dg.continuous
      (rem_codiscrete hw (extraK n m) (extraC n u) lam (l+1)) (fun x => ?_) y
    have hr' := hr x
    rw [prod_large] at hr'
    rw [mul_comm, ← hr', mul_comm, prod_extra (fun k c r => Column.rem (phi W) W.η (k+1) (l+1) (c-x) r)]
    exact he lam x
  intro p hp
  refine (hg p hp).congr ?_
  filter_upwards [((hop.prod isOpen_univ).mem_nhds hp)] with q hq
  exact (eq q.1 hq.1 q.2).symm

#print axioms extra_joint
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
