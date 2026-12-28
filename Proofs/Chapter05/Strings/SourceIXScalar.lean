import StringsIX.SourceIXResponse

/-! In the three-term scalar identity both coefficients are independent of the magnetic field. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction

def eigen {z : ℝ} (a : Branch c z n) (p : Param n) (m : ℕ) (t : ℂ) :=
  raw c p.1 (t+Exchange.offset c p.1) (along c p.2 t)
    (a.line p) (distinguished c n) z m

theorem fundamental_translate {z : ℝ} (a : Branch c z n) (p : Param n) (k : ℕ) (t : ℂ) :
    eigen c a p 1 (t+k*c.eta 0) =
      twist z 1 * dressed c z p k t (a.line p) (distinguished c n) := by
  have hu : (fun i => along c p.2 (t+k*c.eta 0) i+(↑(0:ℕ):ℂ)*c.eta 0) =
      fun i => along c p.2 t i+k*c.eta 0 := by
    funext i; unfold along;ring
  have hv : t+k*c.eta 0+Exchange.offset c p.1+(↑(0:ℕ):ℂ)*c.eta 0 =
      t+Exchange.offset c p.1+k*c.eta 0 := by ring
  have hx (b d : Bool) :
      propagate c (along c p.2 (t+k*c.eta 0)) (pairs n) 0 b (slices c (a.line p)) d =
      propagate c (along c p.2 t) (pairs n) k b (slices c (a.line p)) d := by
    funext j
    unfold propagate
    rw [hu]
  rw [eigen,raw_eq]
  simp only [fusedVector,begin_one,dressed,fundamental,attachStep,baseStep,hx,hv]

theorem scalar_fusion {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ m t,
    eigen c a p 1 (t+↑(m+1:ℕ)*c.eta 0) * eigen c a p (m+1) t =
      bulk (c.eta 0) (along c p.2 t) (pairs n) (m+1) * eigen c a p (m+2) t +
      detWeight c p.1 (t+Exchange.offset c p.1+m*c.eta 0) *
        bulk (c.eta 0) (along c p.2 t) (pairs n) (m+2) * eigen c a p m t := by
  filter_upwards [same_line a] with p h m t
  rw [fundamental_translate,eigen,eigen,eigen,raw_eq,raw_eq,raw_eq]
  rw [mul_mul_mul_comm, mul_comm (twist z 1),twist_succ,
    recurrence c m t (h _ t) (distinguished c n),←twist_drop z m]
  ring

#print axioms fundamental_translate
#print axioms scalar_fusion
end XXZ.StringsIX.Highest.Join
end
