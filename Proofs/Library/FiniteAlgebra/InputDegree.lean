import XXZ.PhaseThreeInput

/-! Step 61 rank, §3. Subtracting the filled reference word from
the position sum, the displacement of W is twice that of its label.
Complementary labels therefore give mean displacement b². -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Input
open Step33 Step36 Step37 RankSum

variable {n b : ℕ}

private abbrev Index (n b : ℕ) := Fin (n - 2*b) ⊕ (Fin b × Fin 2)

private def index (hb : 2*b ≤ n) : Index n b → Fin n :=
  Sum.elim (fun k => ⟨k.val, by omega⟩) (fun p => pairIndex hb p.1 p.2)

private theorem index_bijective (hb : 2*b ≤ n) : Function.Bijective (index hb) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|⟨i,c⟩) (j|⟨j,d⟩) h <;>
      have e := congrArg Fin.val h <;> simp only [index,Sum.elim_inl,Sum.elim_inr,pairIndex] at e
    · exact congrArg Sum.inl (Fin.ext e)
    · omega
    · omega
    have hi : i = j := Fin.ext (by omega)
    have hc : c = d := Fin.ext (by omega)
    rw [hi,hc]
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem sum_all (n : ℕ) : ∑ k : Fin n, (k.val : ℝ) = offset n := by
  cases n with
  | zero => simp [offset]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_range_id_mul_two (n+1))
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
    unfold offset
    push_cast
    linear_combination h / 2

private theorem posSum_ord (s : Word n) :
    (posSum s : ℝ) = ∑ k : Fin n, ((ord s k).val : ℝ) := by
  rw [posSum,Nat.cast_sum,← sum_ord s (fun i => (i.val : ℝ))]

theorem posSum_W (hb : 2*b ≤ n) (v : Fin b.centralBinom) :
    (posSum (W n b hb v) : ℝ) =
      offset n + 2 * ((posSum (label b v) : ℝ) - offset b) := by
  let e := Equiv.ofBijective (index hb) (index_bijective hb)
  have hleft (k : Fin (n-2*b)) :
      (site hb v (e (.inl k))).val = k.val := by
    rw [site,dite_eq_left (show (e (.inl k)).val < n-2*b from k.isLt)]
    rfl
  have hright (i : Fin b) (c : Fin 2) :
      (site hb v (e (.inr (i,c)))).val =
        n-2*b + i.val + (ord (label b v) i).val + c.val := site_pair hb v i c
  rw [posSum_ord, ← site_eq_ord, ← Equiv.sum_comp e
    (fun k => ((site hb v k).val : ℝ)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hleft, Fin.sum_univ_two, hright, Fin.val_zero, Fin.val_one]
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_all, ← posSum_ord]
  unfold offset
  push_cast [Nat.cast_sub hb]
  ring

private theorem sum_posSum_labels (b : ℕ) :
    2 * (∑ v, (posSum (label b v) : ℝ)) = b.centralBinom * offset (2*b) := by
  let e : Equiv.Perm (Word b) := ⟨flipWord,flipWord,flipWord_flipWord,flipWord_flipWord⟩
  have h (s : Word b) : (posSum s : ℝ) + posSum (e s) = offset (2*b) := by
    change (posSum s : ℝ) + posSum (flipWord s) = _
    rw [posSum,posSum,flp_flipWord_val,Nat.cast_sum,Nat.cast_sum,sum_add_sum_compl]
    exact sum_all _
  rw [Equiv.sum_comp (label b) (fun s => (posSum s : ℝ)), two_mul]
  have he := sum_congr (s₁ := univ) rfl (fun s _ => h s)
  rw [sum_add_distrib, Equiv.sum_comp e (fun s => (posSum s : ℝ)),
    sum_const,card_univ,nsmul_eq_mul,sector_card] at he
  exact he

theorem sum_posSum (hb : 2*b ≤ n) :
    ∑ v, (posSum (W n b hb v) : ℝ) =
      b.centralBinom * (offset n + (b:ℝ)^2) := by
  have h := sum_posSum_labels b
  simp only [posSum_W,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold offset at *
  push_cast at h
  linear_combination h

end XXZ.Step61.Fixed.Input
