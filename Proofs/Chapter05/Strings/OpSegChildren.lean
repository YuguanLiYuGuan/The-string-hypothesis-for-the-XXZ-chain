import StringsIX.OpSegFinite

/-! Products at the two child segments. The first four identities and
the quadratic equation require only B(i,k) and A(k,j) as fused
denominators. For the final two quotients we state the additional
nonvanishing conditions explicitly. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion Finset
set_option maxHeartbeats 1050000

variable {q h : ℕ → ℂ} {i k j : ℕ}

structure Conditions (q h : ℕ → ℂ) (i k j : ℕ) : Prop where
  ik : i < k
  kj : k < j
  qi : q i ≠ 0
  qi' : q (i+1) ≠ 0
  qk : q k ≠ 0
  qk' : q (k+1) ≠ 0
  qj : q j ≠ 0
  qj' : q (j+1) ≠ 0
  hi : h i ≠ 0
  hk : h k ≠ 0
  hj : h j ≠ 0
  bik : B q h i k ≠ 0
  akj : A q h k j ≠ 0

theorem one_sub_xi (s : Conditions q h i k j) :
    1 - xi q h i k j = h k * C q h i j / (B q h i k * A q h k j) := by
  rw [xi,one_sub_div (mul_ne_zero s.bik s.akj),
    show B q h i k * A q h k j - C q h i k * C q h k j = h k * C q h i j from
      sub_eq_iff_eq_add.mpr (crossing h s.ik s.kj s.qk s.qk')]

theorem C_product (s : Conditions q h i k j) :
    h k * C q h i j = B q h i k * A q h k j * (1 - xi q h i k j) := by
  rw [one_sub_xi s,mul_div_cancel₀ _ (mul_ne_zero s.bik s.akj)]

theorem a_product (q h : ℕ → ℂ) (i k j : ℕ) :
    aL q h i k j * aR q h i k j = p q h i j * xi q h i k j := by
  simp only [aL,aR,p,xi,div_eq_mul_inv,mul_inv]
  ring

theorem left_sum (s : Conditions q h i k j) :
    1 + aL q h i k j = A q h i k * C q h i j / (A q h k j * h i) := by
  rw [aL,one_add_div (mul_ne_zero s.akj s.hi),left_product h s.ik s.kj s.qi s.qi',
    mul_comm (h i)]

theorem right_sum (s : Conditions q h i k j) :
    1 + aR q h i k j = C q h i j * B q h k j / (B q h i k * h j) := by
  rw [aR,one_add_div (mul_ne_zero s.bik s.hj),right_product h s.ik s.kj s.qj s.qj']

theorem left_child (s : Conditions q h i k j) :
    1 + aL q h i k j = p q h i k * (1 - xi q h i k j) := by
  rw [left_sum s,one_sub_xi s,p]
  field_simp [s.bik,s.hk]

theorem right_child (s : Conditions q h i k j) :
    1 + aR q h i k j = p q h k j * (1 - xi q h i k j) := by
  rw [right_sum s,one_sub_xi s,p]
  field_simp [s.akj,s.hk]

theorem quadratic (s : Conditions q h i k j) :
    (p q h i k * (1 - xi q h i k j) - 1) * (p q h k j * (1 - xi q h i k j) - 1) =
      p q h i j * xi q h i k j := by
  rw [← left_child s,← right_child s,add_sub_cancel_left,add_sub_cancel_left,a_product]

theorem left_denominator (s : Conditions q h i k j) (ha : A q h i j ≠ 0) :
    1 + aL q h i k j / Z q h i j = q k * C q h i j / (A q h k j * q (i+1)) := by
  have he : aL q h i k j / Z q h i j =
      C q h i k * q j / (A q h k j * q (i+1)) := by
    rw [aL,Z]
    field_simp [s.hi]
  have hf : C q h i k * q j + q (i+1) * A q h k j = q k * C q h i j :=
    F_add q h (show i+1 ≤ k from s.ik) s.kj.le
  rw [he,one_add_div (mul_ne_zero s.akj s.qi'),← hf,mul_comm (q (i+1)),add_comm]

theorem right_denominator (s : Conditions q h i k j) (hb : B q h i j ≠ 0) :
    1 + aR q h i k j / W q h i j = q (k+1) * C q h i j / (B q h i k * q j) := by
  have he : aR q h i k j / W q h i j =
      C q h k j * q (i+1) / (B q h i k * q j) := by
    rw [aR,W]
    field_simp [s.hj]
  have hf : B q h i k * q j + q (i+1) * C q h k j = q (k+1) * C q h i j :=
    F_add q h (Nat.succ_le_succ s.ik.le) (show k+1 ≤ j from s.kj)
  rw [he,one_add_div (mul_ne_zero s.bik s.qj),← hf,mul_comm (q (i+1))]

theorem Z_child (s : Conditions q h i k j) (ha : A q h i j ≠ 0) (hc : C q h i j ≠ 0) :
    Z q h i k = (1 + aL q h i k j) / (1 + aL q h i k j / Z q h i j) := by
  rw [left_sum s,left_denominator s ha,Z]
  field_simp [s.akj,s.qi',s.qk]

theorem W_child (s : Conditions q h i k j) (hb : B q h i j ≠ 0) (hc : C q h i j ≠ 0) :
    W q h k j = (1 + aR q h i k j) / (1 + aR q h i k j / W q h i j) := by
  rw [right_sum s,right_denominator s hb,W]
  field_simp [s.bik,s.qj,s.qk']

theorem xi_sums (s : Conditions q h i k j) :
    xi q h i k j = interior q h i k * interior q h k j /
      ((interior q h i k + Y q h k) * (Y q h k + interior q h k j)) := by
  obtain ⟨_,hl,cl⟩ := edge_sums q h s.ik
  obtain ⟨hr,_,cr⟩ := edge_sums q h s.kj
  rw [xi,cl,cr,hl,hr]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp [s.qi',s.qk,s.qk',s.qj]

theorem left_ratio_sums (s : Conditions q h i k j) (ha : A q h i j ≠ 0) :
    1 + aL q h i k j / Z q h i j =
      (interior q h i k + Y q h k + interior q h k j) /
        (Y q h k + interior q h k j) := by
  rw [left_denominator s ha,(edge_sums q h (s.ik.trans s.kj)).2.2,
    (edge_sums q h s.kj).1,interior_split q h s.ik s.kj]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp [s.qi',s.qk,s.qj]

theorem right_ratio_sums (s : Conditions q h i k j) (hb : B q h i j ≠ 0) :
    1 + aR q h i k j / W q h i j =
      (interior q h i k + Y q h k + interior q h k j) /
        (interior q h i k + Y q h k) := by
  rw [right_denominator s hb,(edge_sums q h (s.ik.trans s.kj)).2.2,
    (edge_sums q h s.ik).2.1,interior_split q h s.ik s.kj]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp [s.qi',s.qk',s.qj]

theorem children (s : Conditions q h i k j)
    (ha : A q h i j ≠ 0) (hb : B q h i j ≠ 0) (hc : C q h i j ≠ 0) :
    h k * C q h i j = B q h i k * A q h k j * (1 - xi q h i k j) ∧
    aL q h i k j * aR q h i k j = p q h i j * xi q h i k j ∧
    1 + aL q h i k j = p q h i k * (1 - xi q h i k j) ∧
    1 + aR q h i k j = p q h k j * (1 - xi q h i k j) ∧
    Z q h i k = (1 + aL q h i k j) / (1 + aL q h i k j / Z q h i j) ∧
    W q h k j = (1 + aR q h i k j) / (1 + aR q h i k j / W q h i j) :=
  ⟨C_product s,a_product _ _ _ _ _,left_child s,right_child s,Z_child s ha hc,W_child s hb hc⟩

#print axioms XXZ.StringsIX.Segment.quadratic
#print axioms XXZ.StringsIX.Segment.Z_child
#print axioms XXZ.StringsIX.Segment.W_child
#print axioms XXZ.StringsIX.Segment.children
end XXZ.StringsIX.Segment
end
