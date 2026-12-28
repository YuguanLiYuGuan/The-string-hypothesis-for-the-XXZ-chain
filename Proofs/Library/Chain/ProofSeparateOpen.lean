import ProofSeparateBranches
import ProofSeparateGood

/-! The common open locus for the two actual chains. In addition to
Data.full, the same witnesses obey the individual regularity checks and
the root multisets are pairwise distinct in the correct coordinates. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Complex Matrix Filter
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option maxHeartbeats 460000

variable {L M : ℕ} {l : List (Fin L)}

private theorem per_ne {a b : ℂ} (h : sinh (a-b) ≠ 0) : perY a ≠ perY b := by
  intro he
  have hh : exp (a-b) = exp (-(a-b)) := by
    rw [show -(a-b) = b-a by ring,exp_sub,exp_sub,div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)]
    simpa only [perY,sq] using he
  exact h (by rw [sinh,hh,sub_self,zero_div])

def PeriodicAt (hl : l.Nodup) (hall : ∀ i, i ∈ l) (M : ℕ) (t : Parameters L) :=
  marked (actualData M hl hall) (family l).argument (fun _ => perY)
    (fun s p => PerRegular l p.1.1 p.1.2.1 p.1.2.2 s ((family l).argument s p)) t

def OpenAt (hl : l.Nodup) (hall : ∀ i, i ∈ l) (M : ℕ) (t : Open.Parameters L) :=
  marked (Open.actualData M hl hall) (Open.family l).argument (fun p => opY p.1)
    (fun s p => OpRegular l p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 s
      ((Open.family l).argument s p)) t

theorem periodic_locus (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ x, ∀ᶠ y in 𝓝 x, PeriodicAt hl hall M y ∧ PerGood L M y.1 y.2.2 := by
  let P := family l
  have h := parameters hl hall
  have h₁ : ∀ᶠ y in 𝓝 (initial L), sinh y.1 ≠ 0 → PeriodicAt hl hall M y := by
    unfold PeriodicAt
    refine branches (actualData M hl hall) (family l).argument (fun _ => perY) ?_ ?_
      (fun s p => PerRegular l p.1.1 p.1.2.1 p.1.2.2 s ((family l).argument s p)) ?_
    · intro s i
      simp only [perY,Chain.argument,family]
      fun_prop
    · intro s t i j hij
      apply per_ne
      simpa only [Chain.argument,h.zero,Pi.zero_apply,add_zero,zero_div,sub_zero] using
        h.diff i.val j.val hij.symm
    intro s
    filter_upwards [separated h s] with p hp he hw
    have hb := (P.bethe_equations s p (fun _ => 1) (fun x => x.1.2.2)).mp he.1
    have hh := periodic_sides (P:=P) rfl (fun x => x.2.2) s p hb
    refine ⟨hp,hh,?_⟩
    change vector s (P.B s p) ≠ 0 at hw
    rw [creation_periodic (P:=P) rfl rfl] at hw
    exact hw
  refine open_locus (actualData M hl hall) (A:=fun y =>
    PeriodicAt hl hall M y ∧ PerGood L M y.1 y.2.2) ?_
  filter_upwards [h₁,per_good L M] with y h₁ h₂ hn
  exact ⟨h₁ hn,h₂ hn⟩

theorem open_locus_actual (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ x, ∀ᶠ y in 𝓝 x, OpenAt hl hall M y ∧ OpGood L M y.1 y.2.2.1 y.2.2.2 := by
  let P := Open.family l
  have h := Open.parameters hl hall
  have h₁ : ∀ᶠ y in 𝓝 (Open.initial L), sinh y.1 ≠ 0 → OpenAt hl hall M y := by
    unfold OpenAt
    refine branches (Open.actualData M hl hall) (Open.family l).argument (fun p => opY p.1) ?_ ?_
      (fun s p => OpRegular l p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 s
        ((Open.family l).argument s p)) ?_
    · intro s i
      simp only [opY,Chain.argument,Open.family]
      fun_prop
    · intro s t i j hij
      have hh := mul_ne_zero (h.diff i.val j.val hij.symm) (h.sum rfl i.val j.val)
      rw [Chain.pair] at hh
      have ha (u : Sector L M) (k : u.val) :
          opY (Open.initial L).1 ((Open.family l).argument u (Open.initial L,0) k) =
            sinh ((Open.family l).θ (Open.initial L) k.val)^2 := by
        change sinh (((Open.family l).θ (Open.initial L) k.val + (0 : ℂ) - (0 : ℂ)/2) + 0/2)^2 = _
        rw [add_zero,sub_add_cancel]
      rw [ha,ha]
      exact sub_ne_zero.mp hh
    intro s
    filter_upwards [Open.regular_near h rfl s] with z hz he hw
    let p := fun y : Open.Parameters L => y.2.2.1
    let q := fun y : Open.Parameters L => y.2.2.2
    have hb := (P.bethe_equations s z (fun y => Open.ends (p y.1) (q y.1) y.2)
      (fun y => Open.ends (p y.1) (q y.1) (-y.2))).mp he.1
    have hh := (Open.reflected_sides (P:=P) rfl p q s z).mp hb
    refine ⟨hz.1,hh,hz.2.1,hz.2.2,?_⟩
    change vector s (P.B s z) ≠ 0 at hw
    rw [Open.creation_open (P:=P) rfl q rfl] at hw
    exact hw
  refine open_locus (Open.actualData M hl hall) (A:=fun y =>
    OpenAt hl hall M y ∧ OpGood L M y.1 y.2.2.1 y.2.2.2) ?_
  filter_upwards [h₁,op_good L M] with y h₁ h₂ hn
  exact ⟨h₁ hn,h₂ hn⟩

#print axioms periodic_locus
#print axioms open_locus_actual

end XXZ.Annals55.Separate

