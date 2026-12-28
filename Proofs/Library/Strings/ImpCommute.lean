import StringsIX.ImpAction

/-! Commutation of the fundamental columns with arbitrary
inhomogeneities and field. Reindex the two thermal sites per pair
by Fin L and apply the sector commutation theorem to the
restriction of an arbitrary amplitude. The scale limit includes
the rational case. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Matrix Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Q.Generic.ABA
open Q.Generic.ABA.Limit (s)
open Inversion.Reorder.Fusion.Twisted (passTrace)
namespace Reindex
variable {ι : Type} [DecidableEq ι] {L : ℕ}
variable (e : ι ≃ Fin L)

def bits (s : Word L) (i : ι) := bit (e i) s
def pull (f : SpinAmplitudes ι) (s : Word L) := f (bits e s)

omit [DecidableEq ι] in
theorem injective : Function.Injective (pull e) := by
  intro f g h
  funext x
  let s := univ.filter fun j : Fin L => x (e.symm j) = true
  have hs : bits e s = x := by funext i;simp [bits,bit,s]
  simpa only [pull,hs] using congrFun h s

theorem update (i : ι) (a : Bool) (s : Word L) :
    bits e (put (e i) a s) = Function.update (bits e s) i a := by
  funext j
  by_cases hj : j = i
  · subst j; cases a <;> simp [bits,bit,put]
  have hn := e.injective.ne hj
  cases a <;> simp [bits,bit,put,Function.update_of_ne,hj,hn]

theorem local_gate (i : ι) (η t : ℂ) (f : Aux ι) (k : Bool) :
    pull e (gate 1 η t i f k.toNat) =
      ∑ a : Bool, (Q.Generic.ABA.S (e i) η t k a) *ᵥ pull e (f a.toNat) := by
  funext u
  have h : bit (e i) u = bits e u i := rfl
  have hp (b : Bool) (hb : bits e u i = b) : Function.update (bits e u) i b = bits e u := by
    rw [←hb]
    exact Function.update_eq_self _ _
  cases k <;> cases hu : bits e u i <;>
    simp [site_act,pull,update,gate,Q.Generic.ABA.R,h,hu,hp _ hu,add_comm]

theorem pass_vector (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) (l : List ι) (f : Aux ι) (k : Bool) :
    pull e (Step61.Site.Fusion.pass 1 η (fun i => u-θ (e i)) l f k.toNat) =
      ∑ a : Bool, T (l.map e) η θ u k a *ᵥ pull e (f a.toNat) := by
  induction l generalizing k with
  | nil =>
    cases k <;> simp [T_nil,Step61.Site.Fusion.pass,Matrix.one_apply]
  | cons i l ih =>
    rw [Step61.Site.Fusion.pass,local_gate,List.map_cons,T_cons]
    simp only [ih,Matrix.mul_apply,sum_mulVec,←mulVec_mulVec,mulVec_sum]
    rw [Finset.sum_comm]

def full (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :=
  T l η θ u false false + q • T l η θ u true true

theorem traced (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) (l : List ι) (w : SpinAmplitudes ι) :
    pull e (passTrace 1 η q (fun i => u-θ (e i)) l w) =
      full (l.map e) η θ q u *ᵥ pull e w := by
  have hd (k : Bool) : pull e (Step61.Site.Fusion.pass 1 η (fun i => u-θ (e i)) l
      (slot k.toNat w) k.toNat) = T (l.map e) η θ u k k *ᵥ pull e w := by
    rw [pass_vector]
    have hp (k l : ℕ) : pull e (slot k w l) = if l = k then pull e w else 0 := by
      funext s
      by_cases h : l=k <;> simp [pull,slot,h]
    cases k <;> simp [hp]
  funext x
  have h₁ := congrFun (hd false) x
  have h₂ := congrFun (hd true) x
  simp only [pull,Bool.toNat_false,Bool.toNat_true] at h₁ h₂
  simp [pull,passTrace,sum_range_succ,full,add_mulVec,smul_mulVec,h₁,h₂]

theorem commute {l : List (Fin L)} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (q u v : ℂ) (w : Word L → ℂ) :
    full l η θ q u *ᵥ (full l η θ q v *ᵥ w) =
      full l η θ q v *ᵥ (full l η θ q u *ᵥ w) := by
  funext x
  let p : Sector L x.card := ⟨x,rfl⟩
  have hr (t : ℂ) (r : Word L → ℂ) (j : Sector L x.card) :
      (transfer x.card l η θ q t *ᵥ (fun k => r k.val)) j =
      (full l η θ q t *ᵥ r) j.val :=
    Q.Generic.ABA.restrict _ _ _ _ _ _ _ _
  have hh := congrArg (fun A => A *ᵥ (fun k : Sector L x.card => w k.val))
    (periodic_commute x.card hl hall η θ q u v).eq
  have h (t : ℂ) : transfer x.card l η θ q t *ᵥ (fun k => w k.val) =
      fun j => (full l η θ q t *ᵥ w) j.val := funext (hr t w)
  rw [←mulVec_mulVec,←mulVec_mulVec,h,h] at hh
  have h' := congrFun hh p
  rw [hr,hr] at h'
  exact h'

include e in
theorem tr_commute {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : ι → ℂ) (q u v : ℂ) (w : SpinAmplitudes ι) :
    passTrace 1 η q (fun i => u-θ i) l (passTrace 1 η q (fun i => v-θ i) l w) =
    passTrace 1 η q (fun i => v-θ i) l (passTrace 1 η q (fun i => u-θ i) l w) := by
  let θ' := fun j => θ (e.symm j)
  have ht (t : ℂ) (a : SpinAmplitudes ι) :
      pull e (passTrace 1 η q (fun i => t-θ i) l a) = full (l.map e) η θ' q t *ᵥ pull e a := by
    simpa [θ'] using traced e η θ' q t l a
  have h (j : Fin L) : j ∈ l.map e :=
    List.mem_map.mpr ⟨e.symm j,hall _,e.apply_symm_apply j⟩
  apply injective e
  rw [ht,ht,ht,ht]
  exact commute (hl.map e.injective) h _ _ _ _ _ _

end Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem scaled_commute {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : ι → ℂ) (q u v t : ℂ) (w : SpinAmplitudes ι) :
    action (s t) 1 η q (fun i => u-θ i) l (action (s t) 1 η q (fun i => v-θ i) l w) =
    action (s t) 1 η q (fun i => v-θ i) l (action (s t) 1 η q (fun i => u-θ i) l w) := by
  let A := fun z r => action (s z) 1 η q (fun i => r-θ i) l
  have he (z : ℂ) (hz : z ≠ 0) (x : ι → Bool) :
      A z u (A z v w) x = A z v (A z u w) x := by
    have h (r : ℂ) : (fun i => z*(r-θ i)) = fun i => z*r-z*θ i := by
      funext i;ring
    unfold A
    rw [action_scale_one hz 1 η q (fun i => v-θ i) l w,action_scale hz,
      action_scale_one hz 1 η q (fun i => u-θ i) l w,action_scale hz,h,h,
      Reindex.tr_commute (Fintype.equivFin ι) hl hall (z*η) (fun i => z*θ i) q (z*u) (z*v) w]
  by_cases ht : t = 0
  · subst t
    funext x
    have hc (r p : ℂ) : Continuous fun z => A z r (A z p w) x :=
      action_cont _ _ _ _ _ (fun y => action_cont 1 η q (fun i => p-θ i) l
        (w:=fun _ => w) (fun _ => continuous_const) y) x
    refine tendsto_nhds_unique ((hc u v).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      ((((hc v u).tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he z hz x).symm
  exact funext (he t ht)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reindex.local_gate
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reindex.pass_vector
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reindex.traced
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reindex.commute
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reindex.tr_commute
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.scaled_commute
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
