import AnnalsGibbs.ActionRTT

/-! Ice rule in the finite subset basis, restriction of the twisted
transfer matrix and both vacuum products for inhomogeneous sites. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

variable {l : List (Fin L)}

theorem site_ice (i : Fin L) (η u : ℂ) (a b : Bool) (s t : Word L)
    (h : S i η u a b s t ≠ 0) : s.card + a.toNat = t.card + b.toNat := by
  cases a <;> cases b
  · by_cases hs : s = t
    · simp [hs]
    simp [S,Block.full,Block.site,diagonal_apply_ne _ hs] at h
  · by_cases hi : i ∈ t
    · simp [S,Block.full,Block.site,lower,hi] at h
    by_cases hs : s = insert i t
    · simp [hs,Finset.card_insert_of_notMem hi]
    simp [S,Block.full,Block.site,lower,hi,Pi.single_apply,hs] at h
  · by_cases hi : i ∈ s
    · simp [S,Block.full,Block.site,lower,hi] at h
    by_cases hs : t = insert i s
    · simp [hs,Finset.card_insert_of_notMem hi]
    simp [S,Block.full,Block.site,lower,hi,Pi.single_apply,hs] at h
  · by_cases hs : s = t
    · simp [hs]
    simp [S,Block.full,Block.site,diagonal_apply_ne _ hs] at h

theorem ice (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) (a b : Bool) (s t : Word L)
    (h : T l η θ u a b s t ≠ 0) : s.card + a.toNat = t.card + b.toNat := by
  induction l generalizing a s with
  | nil =>
    by_cases ha : a = b <;> by_cases hs : s = t <;>
      simp_all [T_nil]
  | cons i l ih =>
    rw [T_cons,Matrix.mul_apply,Matrix.sum_apply] at h
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.mul_apply] at hj
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact (site_ice _ _ _ _ _ _ _ (left_ne_zero_of_mul hr)).trans
      (ih _ _ (right_ne_zero_of_mul hr))

theorem restrict (M : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (z u : ℂ)
    (w : Word L → ℂ) (s : Sector L M) :
    (transfer M l η θ z u *ᵥ fun t => w t.val) s =
    (((U l η θ u).A + z • (U l η θ u).D) *ᵥ w) s.val := by
  let F := fun t : Word L => ((U l η θ u).A + z • (U l η θ u).D) s.val t * w t
  have he : ∀ t : {t : Word L // ¬ t.card = M}, F t.val = 0 := by
    intro t
    have hz (a : Bool) : T l η θ u a a s.val t.val = 0 := by
      by_contra h
      exact t.property ((Nat.add_right_cancel (ice _ _ _ _ _ _ _ _ h)).symm.trans s.property)
    have ha : (U l η θ u).A s.val t.val = 0 := hz false
    have hd : (U l η θ u).D s.val t.val = 0 := hz true
    simp [F,ha,hd]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun t : Word L => t.card = M) F
  rw [Finset.sum_eq_zero (fun i _ => he i),add_zero] at hh
  exact hh

def vac (L : ℕ) : Word L → ℂ := Pi.single ∅ 1

set_option maxHeartbeats 800000 in
theorem vacuum_list (hl : l.Nodup) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    (T l η θ u false false *ᵥ vac L = (l.map fun i => sinh (u+η-θ i)).prod • vac L) ∧
    (T l η θ u true true *ᵥ vac L = (l.map fun i => sinh (u-θ i)).prod • vac L) ∧
    (T l η θ u true false *ᵥ vac L = 0) := by
  induction l with
  | nil => simp [T_nil]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨ha,hd,hc⟩ := ih hn
    have hA : S i η (u-θ i) false false *ᵥ vac L = sinh (u+η-θ i) • vac L := by
      simp [vac,S,Block.full,Block.site,funext_iff,Pi.single_apply,show u-θ i+η = u+η-θ i by ring]
    have hD : S i η (u-θ i) true true *ᵥ vac L = sinh (u-θ i) • vac L := by
      simp [vac,S,Block.full,Block.site,funext_iff,Pi.single_apply]
    have hC : S i η (u-θ i) true false *ᵥ vac L = 0 := by
      funext t
      rw [vac,mulVec_single_one]
      by_cases ht : i ∈ t <;> simp [S,Block.full,Block.site,lower,Pi.single_apply,ht,
        Function.swap,Ne.symm (Finset.insert_ne_empty i t)]
    have kill (b : Bool) : (S i η (u-θ i) true false * (T l η θ u false b)) *ᵥ vac L = 0 := by
      rw [(disjoint hi η θ u (u-θ i) false b true false).symm.eq,← mulVec_mulVec,hC,mulVec_zero]
    simp only [T_cons,Matrix.mul_apply (M := S i η (u-θ i)),Fintype.sum_bool,add_mulVec,kill]
    simp only [← mulVec_mulVec,hc,ha,hd,mulVec_smul,hA,hD,mulVec_zero,add_zero,zero_add,
      List.map_cons,List.prod_cons,smul_smul,mul_comm,true_and]

theorem vacuum (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    (U l η θ u).A *ᵥ vac L = (∏ j, sinh (u+η-θ j)) • vac L ∧
    (U l η θ u).D *ᵥ vac L = (∏ j, sinh (u-θ j)) • vac L := by
  have hh (f : Fin L → ℂ) : (l.map f).prod = ∏ i, f i := by
    have h : l.toFinset = Finset.univ := by ext i; simp [hall]
    rw [← List.prod_toFinset _ hl,h]
  obtain ⟨ha,hd,_⟩ := vacuum_list hl η θ u
  rw [hh] at ha hd
  exact ⟨ha,hd⟩

#print axioms site_ice
#print axioms ice
#print axioms restrict
#print axioms vacuum
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
