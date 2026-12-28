import Mathlib
import XXZ.Step34ModesSelection
import XXZ.Step34ModesOpposite
import XXZ.Step34MomentIndex

/-! Off-diagonal compression from the matrix elements in an oriented
determinant basis. Energy restriction and accidental coincidences are
handled here. The three determinant formulas are explicit hypotheses. -/
noncomputable section
open Finset Real
namespace XXZ.Step34.Modes
open Step33
variable {n : ℕ} {e : Pairing n} {w v : Word n} {z : ℝ}

def number (e : Pairing n) (a : Fin (2*n)) : ℕ :=
  index n (e.symm a).1 (e.symm a).2

lemma number_pos (e : Pairing n) (a : Fin (2*n)) : 0 < number e a := index_pos _ _
lemma number_lt (e : Pairing n) (a : Fin (2*n)) : number e a < 2*n+1 := index_lt _ _

lemma number_inj (e : Pairing n) : Function.Injective (number e) := by
  intro a b h
  have he := index_inj h
  exact e.symm.injective (Prod.ext he.1 he.2)

def value (e : Pairing n) (a : Fin (2*n)) := cos (phase (2*n+1) (number e a))

lemma value_inj (e : Pairing n) : Function.Injective (value e) := by
  intro a b h
  exact number_inj e (cos_phase_inj (number_pos e a) (number_lt e a)
    (number_pos e b) (number_lt e b) h)

lemma energy_sum (e : Pairing n) (w : Word n) :
    modeEnergy e w = -2 * ∑ a ∈ w.val, value e a := by
  unfold modeEnergy signedSum
  rw [← Fintype.sum_ite_mem w.val (value e), ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine congrArg (fun t : ℝ => -2 * t) (sum_congr rfl fun i _ => ?_)
  simp [Fintype.sum_bool,signTerm,value,number,index_phase,cos_pi_sub,cos_angle]
  split_ifs <;> ring

lemma energy_diff (he : modeEnergy e w = modeEnergy e v) :
    (∑ a ∈ w.val \ v.val, value e a) = ∑ a ∈ v.val \ w.val, value e a := by
  rw [energy_sum,energy_sum] at he
  exact sum_sdiff_eq_sum_sdiff_iff.mpr (mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) he)

lemma opp_pair {a b : Fin (2*n)} (hs : number e a + number e b = 2*n+1) :
    ∃ i : Fin n, ({a,b} : Finset _) = {e (i,true),e (i,false)} := by
  obtain ⟨⟨i,c⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,d⟩,rfl⟩ := e.surjective b
  cases c <;> cases d <;> simp [number,index] at hs
  · omega
  · have eq : i = j := Fin.ext (by omega)
    subst j
    exact ⟨i,pair_comm _ _⟩
  · have eq : i = j := Fin.ext (by omega)
    subst j
    exact ⟨i,rfl⟩
  · omega

lemma moves_of_diff {i j : Fin n}
    (hw : w.val \ v.val = {e (i,true),e (i,false)})
    (hv : v.val \ w.val = {e (j,true),e (j,false)}) : Moves e w v (i,j) := by
  refine ⟨fun c => ?_,fun c => ?_,?_⟩
  · exact (mem_sdiff.mp (show e (i,c) ∈ w.val \ v.val by rw [hw]; cases c <;> simp)).1
  · exact (mem_sdiff.mp (show e (j,c) ∈ v.val \ w.val by rw [hv]; cases c <;> simp)).2
  · ext a
    have hw' : a ∈ w.val \ v.val ↔ a ∈ ({e (i,true),e (i,false)} : Finset _) := hw ▸ Iff.rfl
    have hv' : a ∈ v.val \ w.val ↔ a ∈ ({e (j,true),e (j,false)} : Finset _) := hv ▸ Iff.rfl
    simp only [target,mem_insert,mem_erase,mem_sdiff,mem_singleton] at hw' hv' ⊢
    tauto

def element (e : Pairing n) (a b c d : Fin (2*n)) :=
  ∑ r ∈ Ico 1 (2*n), minor (2*n+1) (number e a) (number e b) r *
    minor (2*n+1) (number e c) (number e d) r

/-- Three elementary determinant inputs. In the middle case only vanishing
of the minor sum is needed. The last case fixes the orientation of pairs. -/
structure RawOff (e : Pairing n) (w v : Word n) (z : ℝ) : Prop where
  large : 2 < (w.val \ v.val).card → z = 0
  two : ∀ a b c d, a ≠ b → c ≠ d → w.val \ v.val = {a,b} →
    v.val \ w.val = {c,d} → ∃ t : ℝ, z = t * element e a b c d
  paired : ∀ i j, Moves e w v (i,j) →
    z = -2 * element e (e (i,true)) (e (i,false)) (e (j,true)) (e (j,false))

lemma element_range (e : Pairing n) (a b c d : Fin (2*n)) :
    element e a b c d = ∑ r ∈ range (2*n+1),
      minor (2*n+1) (number e a) (number e b) r * minor (2*n+1) (number e c) (number e d) r :=
  physical_range _ _ _ _ _ (by omega)

lemma paired_value {i j : Fin n} (ne : i ≠ j) :
    -2 * element e (e (i,true)) (e (i,false)) (e (j,true)) (e (j,false)) =
      -(8/(2*(n:ℝ)+1)) * (cosine n i * cosine n j) := by
  rw [element_range]
  simp only [number,Equiv.symm_apply_apply,index,↓reduceIte,Bool.false_eq_true]
  rw [show 2*n-i.val = (2*n+1)-(i.val+1) by omega,
      show 2*n-j.val = (2*n+1)-(j.val+1) by omega,
      opposite _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      ← cos_angle, ← cos_angle]
  unfold angle
  push_cast
  ring

lemma neighbor_of_nonzero (raw : RawOff e w v z) (hne : w ≠ v)
    (he : modeEnergy e w = modeEnergy e v) (hz : z ≠ 0) : Neighbor e w v := by
  have hd := energy_diff he
  have hc := card_sdiff_comm (show w.val.card = v.val.card by rw [w.property,v.property])
  have hsize : (w.val \ v.val).card = 2 := by
    have h0 : (w.val \ v.val).card ≠ 0 := by
      intro h
      exact hne (Subtype.ext (eq_of_subset_of_card_le
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) (by rw [w.property,v.property])))
    have h1 : (w.val \ v.val).card ≠ 1 := by
      intro h
      obtain ⟨a,ha⟩ := card_eq_one.mp h
      obtain ⟨b,hb⟩ := card_eq_one.mp (hc.symm.trans h)
      rw [ha,hb,sum_singleton,sum_singleton] at hd
      have eq := value_inj e hd
      subst b
      exact (mem_sdiff.mp (show a ∈ w.val \ v.val by simp [ha])).2
        (mem_sdiff.mp (show a ∈ v.val \ w.val by simp [hb])).1
    have h2 := mt raw.large hz
    omega
  obtain ⟨a,b,ab,hw⟩ := card_eq_two.mp hsize
  obtain ⟨c,d,cd,hv⟩ := card_eq_two.mp (hc.symm.trans hsize)
  obtain ⟨t,ht⟩ := raw.two a b c d ab cd hw hv
  have ha : a ∉ v.val := (mem_sdiff.mp (show a ∈ w.val \ v.val by simp [hw])).2
  have hac : a ≠ c := fun eq => ha (eq.symm ▸
    (mem_sdiff.mp (show c ∈ v.val \ w.val by simp [hv])).1)
  have had : a ≠ d := fun eq => ha (eq.symm ▸
    (mem_sdiff.mp (show d ∈ v.val \ w.val by simp [hv])).1)
  rw [hw,hv,sum_pair ab,sum_pair cd] at hd
  have hcouple : element e a b c d ≠ 0 := fun eq => hz (by rw [ht,eq,mul_zero])
  rw [element_range] at hcouple
  obtain ⟨hab,hcd⟩ := selection (number_pos e a) (number_lt e a) (number_pos e b)
    (number_lt e b) (number_pos e c) (number_lt e c) (number_pos e d) (number_lt e d)
    ((number_inj e).ne hac) ((number_inj e).ne had) hd hcouple
  obtain ⟨i,hw'⟩ := opp_pair hab
  obtain ⟨j,hv'⟩ := opp_pair hcd
  exact ⟨(i,j),moves_of_diff (hw.trans hw') (hv.trans hv')⟩

theorem offdiag (raw : RawOff e w v z) (hne : w ≠ v) (he : modeEnergy e w = modeEnergy e v) :
    z = compression e (cosine n) w v := by
  simp only [compression,Matrix.of_apply,if_neg hne]
  by_cases h : Neighbor e w v
  · obtain ⟨⟨i,j⟩,hm⟩ := h
    rw [raw.paired _ _ hm, paired_value hm.diff, exchange_at_move hm]
  · have hz : z = 0 := by
      by_contra hn
      exact h (neighbor_of_nonzero raw hne he hn)
    simp [exchange,h,hz]

end XXZ.Step34.Modes
