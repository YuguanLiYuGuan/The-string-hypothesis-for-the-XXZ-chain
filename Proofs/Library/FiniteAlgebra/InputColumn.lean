import XXZ.PhaseThreeInputBlock
import XXZ.PhaseThreeLinkDet

/-! Step 61 rank, §4. Indexing full columns by words with the same
number of doubly occupied pairs preserves each group's degree sum.
The central window only uses a subset of these columns. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Input
open Step33 Step34 Step37

variable {n : ℕ}

def level (p : Pairing n) (w : Word n) : Fin (n/2+1) :=
  ⟨(doubles p w).card,by have := card_decomp p w; omega⟩

def blockEquiv (p : Pairing n) (b : Fin (n/2+1)) :
    Block n b.val ≃ {w : Word n // level p w = b} :=
  Fintype.equivOfCardEq (by
    have e : (univ.filter fun w => level p w = b) =
        univ.filter fun w => (doubles p w).card = b.val := by
      ext w
      simp only [mem_filter,Fin.ext_iff,level]
    rw [card_block,Fintype.card_subtype,e,count_doubles p (block_le b)])

def columnEquiv (p : Pairing n) : Column n ≃ Word n :=
  (Equiv.sigmaCongrRight (blockEquiv p)).trans (Equiv.sigmaFiberEquiv (level p))

theorem level_column (p : Pairing n) (c : Column n) : level p (columnEquiv p c) = c.1 :=
  (blockEquiv p c.1 c.2).property

theorem grouped (p : Pairing n) :
    GroupDegrees p (fun w => colDegree ((columnEquiv p).symm w)) := by
  intro b hb
  let i : Fin (n/2+1) := ⟨b,by omega⟩
  have he (w : Word n) :
      w ∈ univ.filter (fun w => (doubles p w).card = b) ↔ level p w = i := by
    simp only [mem_filter,mem_univ,true_and,Fin.ext_iff,level,i]
  rw [sum_subtype _ he, ← Equiv.sum_comp (blockEquiv p i), ← sum_block_fourMean hb]
  refine congrArg (fun t : ℝ => 4*t) (sum_congr rfl fun z _ => ?_)
  change (colDegree ((columnEquiv p).symm (columnEquiv p ⟨i,z⟩)) : ℝ) = _
  rw [Equiv.symm_apply_apply]
  rfl

def signIndex (n b : ℕ) : Fin (multiplicity n b) ≃ Sign.Index n (n-2*b) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,card_index]; rfl)

def winLevel (b : ↥(centralWindow n)) : Fin (n/2+1) :=
  ⟨b.val,by have := (mem_filter.mp b.property).2.1; omega⟩

def windowColumn (n : ℕ) : WindowColumn n Nat.centralBinom ↪ Column n where
  toFun j := ⟨winLevel j.1.1, signIndex n j.1.1.val j.1.2, j.2⟩
  inj' := by
    rintro ⟨⟨b,t⟩,u⟩ ⟨⟨c,s⟩,v⟩ h
    have hbc : b = c := Subtype.ext (congrArg (fun z : Column n => z.1.val) h)
    subst c
    have h' := (Sigma.mk.inj h).2
    have e : (signIndex n b.val t,u) = (signIndex n b.val s,v) := eq_of_heq h'
    obtain ⟨ht,hu⟩ := Prod.mk.inj e
    rw [(signIndex n b.val).injective ht,hu]

def windowOps (A : ∀ b : Fin (n/2+1), Sign.Index n (n-2*b.val) → Mat n) :
    WindowGroup n → Mat n :=
  fun j => A (winLevel j.1) (signIndex n j.1.val j.2)

theorem originalRank (hn : 2 ≤ n) (p : Pairing n)
    (A : Matrix (Word n) (Column n) ℝ)
    (ha : (A.submatrix id (columnEquiv p).symm).det ≠ 0)
    (hz : ∀ s c, colDegree c < posSum s → A s c = 0)
    (T : ∀ b : Fin (n/2+1), Sign.Index n (n-2*b.val) → Mat n)
    (he : ∀ s c, colDegree c ≤ posSum s →
      T c.1 c.2.1 s (W n c.1.val (block_le c.1) c.2.2) = A s c) :
    OriginalRank (window n) (windowOps T) := by
  refine OriginalRank.of_degree hn (grouped p) _ ha (fun s c => hz s _)
    ((windowColumn n).trans (columnEquiv p).toEmbedding) _ _ ?_
  intro s j
  change colDegree ((columnEquiv p).symm (columnEquiv p (windowColumn n j))) ≤ posSum s →
    _ = A s ((columnEquiv p).symm (columnEquiv p (windowColumn n j)))
  rw [Equiv.symm_apply_apply]
  exact he s (windowColumn n j)

end XXZ.Step61.Fixed.Input
