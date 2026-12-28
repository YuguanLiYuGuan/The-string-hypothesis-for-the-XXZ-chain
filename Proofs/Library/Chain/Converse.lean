import Return

/-! Converse to the projection of a closed exchange history to its records.
The occupancy test is needed only at actual event times. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L : ℕ} {x y : Bits L} {e : HopEvent L} {w : List (HopEvent L)}

def afterEvents (y : Bits L) (w : List (HopEvent L)) (i : Fin L) : ℤ :=
  (if y i then 1 else 0) + total (bondEvents w i.val) - total (bondEvents w (i.val+1))

def prefixAt (w : List (HopEvent L)) (t : ℝ) :=
  w.filter fun a => decide (a.2.1 ≤ t)

theorem after_cons (he : IsHop e x y) (w : List (HopEvent L)) (i : Fin L) :
    afterEvents y (e :: w) i = afterEvents x w i := by
  rw [afterEvents,total_bondEvents_cons,total_bondEvents_cons,afterEvents,he.site_balance i]
  omega

theorem bit_eq {a b : Bool} (h : (if a then 1 else 0 : ℤ) = if b then 1 else 0) :
    a = b := by cases a <;> cases b <;> simp_all

theorem end_unique {u : Bits L} (h : HopChain x y w) (h' : HopChain u y w) : x = u := by
  funext i
  exact bit_eq ((h.site_balance i).trans (h'.site_balance i).symm)

private theorem hop_of_diff (i j : Fin L) (hij : i ≠ j) (x y : Bits L)
    (hx : ∀ k, (if x k then 1 else 0 : ℤ) =
      (if y k then 1 else 0) + (if k = j then 1 else 0) - (if k = i then 1 else 0)) :
    Moves i j x y := by
  have hi := hx i
  have hj := hx j
  simp only [ite_eq_right hij,ite_eq_right (Ne.symm hij)] at hi hj
  refine ⟨?_,?_,?_⟩
  · revert hi
    cases x i <;> cases y i <;> decide
  · revert hj
    cases x j <;> cases y j <;> decide
  · intro k h₁ h₂
    apply bit_eq
    simpa only [ite_eq_right h₁,ite_eq_right h₂,add_zero,sub_zero] using hx k

theorem hop_of_event (hb : e.1.val + 1 < L)
    (hf : ∀ k, (if x k then 1 else 0 : ℤ) = afterEvents y [e] k) : IsHop e x y := by
  let j : Fin L := ⟨_,hb⟩
  have hij : e.1.val + 1 = j.val := rfl
  have hd : e.1 ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hx (k : Fin L) : (if x k then 1 else 0 : ℤ) = (if y k then 1 else 0) +
      (if k = j then sign e.2 else 0) - (if k = e.1 then sign e.2 else 0) := by
    have h₁ : e.1.val + 1 = k.val ↔ k = j := by omega
    have h₂ : e.1.val + 1 = k.val + 1 ↔ k = e.1 := by omega
    rw [hf,afterEvents,total_bondEvents_cons,total_bondEvents_cons]
    simp only [h₁,h₂]
    simp [bondEvents,total]
  refine ⟨j,hij,?_⟩
  split
  · rename_i h
    apply hop_of_diff _ _ hd
    intro k
    simpa only [sign,ite_eq_left h] using hx k
  · rename_i h
    apply hop_of_diff _ _ hd.symm
    intro k
    have hk := hx k
    simp only [sign,ite_eq_right h] at hk
    split_ifs at * <;> omega

theorem chain_of_prefix
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (hb : ∀ a ∈ w, a.1.val + 1 < L)
    (hp : ∀ a ∈ w, ∀ i, afterEvents y (prefixAt w a.2.1) i ∈ Set.Icc (0:ℤ) 1) :
    ∃! x, HopChain x y w := by
  induction w generalizing y with
  | nil => exact ⟨y,.nil _,fun _ h => end_unique h (.nil _)⟩
  | cons e w ih =>
    obtain ⟨he,ho'⟩ := List.pairwise_cons.mp ho
    have ht : prefixAt (e::w) e.2.1 = [e] := by
      have h : w.filter (fun a => decide (a.2.1 ≤ e.2.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun a ha => by simp [not_le.mpr (he _ ha)]
      simp [prefixAt,h]
    let v : Bits L := fun i => decide (afterEvents y [e] i = 1)
    have hv : IsHop e v y := by
      apply hop_of_event (hb e (by simp))
      intro i
      have h := hp e (by simp) i
      rw [ht,Set.mem_Icc] at h
      simp only [v,decide_eq_true_eq]
      split <;> omega
    obtain ⟨u,hu,_⟩ := ih (y := v) ho' (fun a ha => hb a (by simp [ha])) (by
      intro a ha i
      have h := hp a (by simp [ha]) i
      have hd : prefixAt (e::w) a.2.1 = e :: prefixAt w a.2.1 := by
        simp [prefixAt,(he _ ha).le]
      rwa [hd, after_cons hv] at h)
    exact ⟨u,.cons hv hu,fun _ h => end_unique h (.cons hv hu)⟩

theorem closed_of_records (B : ℕ → Record)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (hb : ∀ a ∈ w, a.1.val + 1 < L)
    (ht : ∀ a ∈ w, a.2.1 ∈ Set.Ioo (0:ℝ) 1)
    (he : ∀ i ≤ L, bondEvents w i = (B i).events)
    (ha : ∀ i : Fin L, admissible (B i.val) (B (i.val+1)) (y i)) :
    HopChain y y w := by
  have hp (a : HopEvent L) (hm : a ∈ w) (i : Fin L) :
      afterEvents y (prefixAt w a.2.1) i ∈ Set.Icc (0:ℤ) 1 := by
    rw [afterEvents,prefixAt,bondEvents_filter_time,bondEvents_filter_time,
      he i.val i.isLt.le,he (i.val+1) i.isLt]
    exact ha i _ (Set.Ioo_subset_Icc_self (ht _ hm))
  obtain ⟨x,hx,_⟩ := chain_of_prefix ho hb hp
  have hxy : x = y := by
    funext i
    apply bit_eq
    rw [hx.site_balance i,he i.val i.isLt.le,he (i.val+1) i.isLt,
      (B i.val).balanced,(B (i.val+1)).balanced,add_zero,sub_zero]
  rwa [hxy] at hx

end XXZ.AnnalsGibbs.Original
