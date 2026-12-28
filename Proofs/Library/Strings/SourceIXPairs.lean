import StringsIX.SourceIXDecompose
import AnnalsGibbs.PVIIIMatrix

/-! Auxiliary trace grouped by total auxiliary weight, in the order of PVIIISplit. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction
variable {ι : Type} [DecidableEq ι] (e v : ℂ) (u : ι → ℂ) (l : List ι)
  (x : ι → Bool)

theorem onTwo_add (hl : l.Nodup) (m k : ℕ) (b : Bool)
    (f g : Fin c.s → Spin.Space ι) :
    onTwo c e v m k b u l x (f+g) =
    onTwo c e v m k b u l x f + onTwo c e v m k b u l x g := by
  unfold onTwo
  rw [←operation2_add]
  congr 1
  funext a j i
  have h := old_new m (c.eta 0) u (fun i => u i+m*c.eta 0) (fun _ => rfl) l hl
  simp only [passTwo,h,freshPass_add,oldPass_add,Pi.add_apply]

def part (m k : ℕ) (w : Fin c.s → SpinAmplitudes ι) :=
  onOne c e v m k u l x (fun i => slot k (w i))
def term (m k : ℕ) (b : Bool) (w : Fin c.s → SpinAmplitudes ι) :=
  onTwo c e v m k b u l x (fun i => Spin.basis b k (w i))

theorem start_pair (m : ℕ) (w : Fin c.s → SpinAmplitudes ι) :
    term c e v u l x m 0 false w =
      bulk (c.eta 0) u l m • part c e v u l x (m+1) 0 w := by
  have h := total_sym c e v m 0 u l x (Nat.zero_le _) false (fun i => slot 0 (w i))
  simp only [inc_zero,Bool.toNat_false,Nat.add_zero] at h
  exact h

theorem last_pair (m : ℕ) (w : Fin c.s → SpinAmplitudes ι) :
    term c e v u l x m m true w =
      bulk (c.eta 0) u l m • part c e v u l x (m+1) (m+1) w := by
  refine Eq.trans ?_ (total_sym c e v m m u l x le_rfl true (fun i => slot (m+1) (w i)))
  apply operation2_ext
  intro a j hj
  funext i
  exact (Eqv.basis_top m (w i)).jointPass (c.eta 0) u l a j hj x

theorem middle_pair (hl : l.Nodup) (m k : ℕ) (hk : k ≤ m)
    (w : Fin c.s → SpinAmplitudes ι) :
    term c e v u l x (m+1) (k+1) false w + term c e v u l x (m+1) k true w =
      bulk (c.eta 0) u l (m+1) • part c e v u l x (m+2) (k+1) w +
      detWeight c e (v+m*c.eta 0) • bulk (c.eta 0) u l (m+2) • part c e v u l x m k w := by
  let a := fun i => Spin.basis false (k+1) (w i)
  let d := fun i => Spin.basis true k (w i)
  have hu := total_sym c e v (m+1) (k+1) u l x (Nat.succ_le_succ hk)
    false (fun i => slot (k+1) (w i))
  have h0 : (fun i => inc (slot (k+1) (w i))) = a+d := by
    funext i
    exact inc_succ _ _
  simp only [Bool.toNat_false,Nat.add_zero,h0,onTwo_add c e v u l x hl] at hu
  have hd := total_quot c e v m k u l x hk d
  have h1 : (fun i => quot (d i)) = fun i => slot k (w i) := by
    funext i
    exact quot_true _ _
  rw [h1] at hd
  unfold part term
  rw [←hu,←hd]
  unfold a d
  abel

#print axioms onTwo_add
#print axioms start_pair
#print axioms last_pair
#print axioms middle_pair
end XXZ.StringsIX.Highest.Join
end
