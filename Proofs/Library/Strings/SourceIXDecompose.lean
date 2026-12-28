import StringsIX.SourceIXOperations
import StringsIX.SourceIXQuotient

/-! Combine the ordinary tensor product with the extra site before forming the trace. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix 
open Step61.Site.Fusion.Spin hiding localAction
variable {ι : Type} [DecidableEq ι]

def passOne (m : ℕ) (u : ι → ℂ) (l : List ι) (x : ι → Bool)
    (f : Fin c.s → Aux ι) (j : ℕ) (i : Fin c.s) :=
  Step61.Site.Fusion.pass m (c.eta 0) u l (f i) j x

def passTwo (m : ℕ) (u : ι → ℂ) (l : List ι) (x : ι → Bool)
    (f : Fin c.s → Spin.Space ι) (b : Bool) (j : ℕ) (i : Fin c.s) :=
  jointPass m (c.eta 0) u l (f i) b j x

def onOne (e v : ℂ) (m k : ℕ) (u : ι → ℂ) (l : List ι) (x : ι → Bool)
    (f : Fin c.s → Aux ι) :=
  operation c e v m k (passOne c m u l x f)

def onTwo (e v : ℂ) (m k : ℕ) (d : Bool) (u : ι → ℂ) (l : List ι)
    (x : ι → Bool) (f : Fin c.s → Spin.Space ι) :=
  operation2 c e v m k d (passTwo c m u l x f)

variable (e v : ℂ) (m k : ℕ) (u : ι → ℂ) (l : List ι) (x : ι → Bool)

theorem total_sym (hk : k ≤ m) (b : Bool) (f : Fin c.s → Aux ι) :
    onTwo c e v m k b u l x (fun i => inc (f i)) =
    bulk (c.eta 0) u l m • onOne c e v (m+1) (k+b.toNat) u l x f := by
  unfold onTwo onOne
  rw [← operation_smul,append_eval c e v m k hk]
  refine operation2_ext c e v m k b fun d j hj => ?_
  funext i
  exact joint_sym m (c.eta 0) u l (f i) d j hj x

theorem total_quot (hk : k ≤ m) (f : Fin c.s → Spin.Space ι) :
    onTwo c e v (m+1) k true u l x f - onTwo c e v (m+1) (k+1) false u l x f =
    detWeight c e (v+m*c.eta 0) • bulk (c.eta 0) u l (m+2) •
      onOne c e v m k u l x (fun i => quot (f i)) := by
  unfold onTwo onOne
  rw [quotient_eval c e v m k hk]
  apply congrArg (detWeight c e (v+m*c.eta 0) • ·)
  rw [←operation_smul]
  refine operation_ext c e v m k fun j hj => ?_
  funext i
  exact joint_quot m (c.eta 0) u l (f i) j hj x

#print axioms total_sym
#print axioms total_quot
end XXZ.StringsIX.Highest.Join
end
