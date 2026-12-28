import ProofSeparateRoots
import AnnalsGibbs.FactorFamily
import AnnalsGibbs.OpBasisResult

/-! §2. Distinct actual joint eigenvalue functions from distinct root
multisets. The polynomial identity is for the same root list used to
create the Bethe vector, not an existentially reselected polynomial. -/
noncomputable section
namespace XXZ.Annals55.Separate
open Complex Matrix Filter
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {θ : Fin L → ℂ} {η z p q : ℂ}

abbrev Roots (L M : ℕ) := ∀ s : Sector L M, s.val → ℂ

def perVector (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (s : Sector L M) (v : s.val → ℂ) :=
  vector s (fun i => (U l η θ (v i)).B)

def opVector (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q : ℂ) (s : Sector L M) (v : s.val → ℂ) :=
  vector s (fun i => Open.creation l η θ q (v i))

def PerRegular (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (z : ℂ)
    (s : Sector L M) (v : s.val → ℂ) :=
  (∀ i j, i ≠ j → sinh (v i - v j) ≠ 0) ∧
  (∀ i, (∏ j, sinh (v i + η - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j - η)) =
      z * (∏ j, sinh (v i - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j + η))) ∧
  perVector l η θ s v ≠ 0

def OpRegular (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ)
    (s : Sector L M) (v : s.val → ℂ) :=
  (∀ i j, i ≠ j → Open.Regular η (v i) (v j)) ∧ Open.Bethe η θ p q v ∧
  (∀ i, Open.t η (v i) ≠ 0) ∧ (∀ i, Open.r η (v i) ≠ 0) ∧
  opVector l η θ q s v ≠ 0

private theorem per_eigen (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    {s : Sector L M} {v : s.val → ℂ} (h : PerRegular l η θ z s v) :
    ∃ f : ℂ → ℂ,
      (∀ u, transfer M l η θ z u *ᵥ perVector l η θ s v = f u • perVector l η θ s v) ∧
      Solves η (perA θ η) (perD θ z) f (fun u => ∏ i, sinh (u-v i)) := by
  let w := perVector l η θ s v
  let F := fun u => transfer M l η θ z u *ᵥ w
  let R := fun u => (∏ j, sinh (u + η - θ j)) * (∏ i, sinh (u - v i - η)) +
       z * (∏ j, sinh (u - θ j)) * (∏ i, sinh (u - v i + η))
  have ho (u) (hu : ∀ i, sinh (u - v i) ≠ 0) : (∏ i, sinh (u-v i)) • F u = R u • w :=
    periodic hl hall he θ z s v h.1 h.2.1 u hu
  obtain ⟨τ,hτ,hR⟩ := through_zeros h.2.2 v F R (transfer_cont _ _ _ _ w)
    (by unfold R;fun_prop) ho
  refine ⟨τ,hτ,fun u => ?_⟩
  rw [hR]
  simp only [R,perA,perD,RegularLimit.sites,
    show ∀ a : ℂ, u-a-η = u-η-a by intros;ring,
    show ∀ a : ℂ, u-a+η = u+η-a by intros;ring]

private theorem op_eigen (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    {s : Sector L M} {v : s.val → ℂ} (h : OpRegular l η θ p q s v) :
    ∃ f : ℂ → ℂ,
      (∀ u, Open.transfer M l η θ p q u *ᵥ opVector l η θ q s v = f u • opVector l η θ q s v) ∧
      Solves η (opA θ η p q) (opD θ η p q) (fun u => Open.t η u * f u)
        (Open.poly η v Finset.univ) := by
  obtain ⟨hv,hb,ht,hr,hw⟩ := h
  obtain ⟨f,_,hf,hs⟩ := Open.eigenvalue θ p q s v hl hall he hv hb ht hr hw
  exact ⟨f,hf,hs⟩

theorem periodic_distinct (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (hM : M ≤ L) (hg : PerGood L M η z)
    (v : Roots L M) (hv : ∀ s, PerRegular l η θ z s (v s))
    (hs : Function.Injective fun s => table perY (v s)) :
    ∃ f : Sector L M → ℂ → ℂ, Function.Injective f ∧ ∀ s,
      (∀ u, transfer M l η θ z u *ᵥ perVector l η θ s (v s) =
        f s u • perVector l η θ s (v s)) ∧
      Solves η (perA θ η) (perD θ z) (f s) (fun u => ∏ i, sinh (u-v s i)) := by
  choose f hf using fun s => per_eigen hl hall he (hv s)
  refine ⟨f,?_,hf⟩
  intro s t heq
  have hc (j : Sector L M) : Fintype.card j.val = M :=
    (Fintype.card_coe j.val).trans j.property
  have hu := (hf s).2
  rw [heq] at hu
  exact hs (per_table hM hg (hc s) (hc t) hu (hf t).2)

theorem open_distinct (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (hM : M ≤ L) (hg : OpGood L M η p q)
    (v : Roots L M) (hv : ∀ s, OpRegular l η θ p q s (v s))
    (hs : Function.Injective fun s => table (opY η) (v s)) :
    ∃ f : Sector L M → ℂ → ℂ, Function.Injective f ∧ ∀ s,
      (∀ u, Open.transfer M l η θ p q u *ᵥ opVector l η θ q s (v s) =
        f s u • opVector l η θ q s (v s)) ∧
      Solves η (opA θ η p q) (opD θ η p q) (fun u => Open.t η u * f s u)
        (Open.poly η (v s) Finset.univ) := by
  choose f hf using fun s => op_eigen hl hall he (hv s)
  refine ⟨f,?_,hf⟩
  intro s t heq
  have hc (j : Sector L M) : Fintype.card j.val = M :=
    (Fintype.card_coe j.val).trans j.property
  have hu := (hf s).2
  rw [heq] at hu
  exact hs (op_table hM hg (hc s) (hc t) hu (hf t).2)

#print axioms periodic_distinct
#print axioms open_distinct

end XXZ.Annals55.Separate

