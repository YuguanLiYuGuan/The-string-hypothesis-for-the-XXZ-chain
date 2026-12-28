import XXZ.PhaseThreeRankSum

/-! Step 61 rank, §3. If the selected sites of a half-filled word on
2b sites are r₀ < ⋯ < r_{b-1}, the corresponding rectangle has row
lengths rᵢ − i in reverse order. Repeating each row twice produces two
consecutive occupied sites beginning at n − 2b + i + rᵢ. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Input
open Step33 Step36 Step37

variable {n b : ℕ}

def label (b : ℕ) : Fin b.centralBinom ≃ Word b :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, sector_card]; rfl)

def rankSite (v : Fin b.centralBinom) : Fin b ↪o Fin (2*b) := ord (label b v)

private def row (hb : 2*b ≤ n) (k : Fin n) (hk : ¬ k.val < n - 2*b) : Fin b :=
  ⟨(k.val - (n-2*b))/2, by omega⟩

/-- Occupied positions in increasing order, indexed from zero. -/
def site (hb : 2*b ≤ n) (v : Fin b.centralBinom) (k : Fin n) : Fin (2*n) :=
  if hk : k.val < n - 2*b then ⟨k.val,by omega⟩
  else
    let i := row hb k hk
    ⟨n-2*b + i.val + (rankSite v i).val + (k.val-(n-2*b))%2, by omega⟩

theorem site_strictMono (hb : 2*b ≤ n) (v : Fin b.centralBinom) :
    StrictMono (site hb v) := by
  intro k l hkl
  rw [Fin.lt_def]
  unfold site
  split_ifs with hk hl hl
  · exact hkl
  · dsimp
    omega
  · omega
  let i := row hb k hk
  let j := row hb l hl
  have hi : i.val = (k.val-(n-2*b))/2 := rfl
  have hj : j.val = (l.val-(n-2*b))/2 := rfl
  change n-2*b + i.val + (rankSite v i).val + (k.val-(n-2*b))%2 <
    n-2*b + j.val + (rankSite v j).val + (l.val-(n-2*b))%2
  by_cases hij : i = j
  · rw [hij] at hi ⊢
    omega
  have h := (rankSite v).strictMono (show i < j by omega)
  omega

def W (n b : ℕ) (hb : 2*b ≤ n) (v : Fin b.centralBinom) : Word n :=
  ⟨univ.image (site hb v), by
    rw [card_image_of_injective _ (site_strictMono hb v).injective,card_univ,Fintype.card_fin]⟩

theorem site_eq_ord (hb : 2*b ≤ n) (v : Fin b.centralBinom) :
    site hb v = ord (W n b hb v) :=
  orderEmbOfFin_unique (W n b hb v).property
    (fun k => mem_image.mpr ⟨k,mem_univ _,rfl⟩) (site_strictMono hb v)

theorem full (hb : 2*b ≤ n) (v : Fin b.centralBinom)
    (k : Fin (2*n)) (hk : k.val < n-2*b) : k ∈ (W n b hb v).val := by
  let l : Fin n := ⟨k.val,by omega⟩
  refine mem_image.mpr ⟨l,mem_univ _,?_⟩
  rw [site,dite_eq_left (show l.val < n-2*b from hk)]

def pairIndex (hb : 2*b ≤ n) (i : Fin b) (c : Fin 2) : Fin n :=
  ⟨n - 2*b + 2*i.val + c.val, by omega⟩

theorem site_pair (hb : 2*b ≤ n) (v : Fin b.centralBinom) (i : Fin b) (c : Fin 2) :
    (site hb v (pairIndex hb i c)).val =
      n - 2*b + i.val + (rankSite v i).val + c.val := by
  have hk : ¬ (pairIndex hb i c).val < n - 2*b := by simp only [pairIndex]; omega
  have he : row hb (pairIndex hb i c) hk = i := by
    apply Fin.ext
    simp only [row,pairIndex]
    omega
  rw [site,dite_eq_right hk]
  simp only [he]
  simp only [pairIndex]
  omega

theorem W_injective (hb : 2*b ≤ n) : Function.Injective (W n b hb) := by
  intro u v h
  have e : site hb u = site hb v := by rw [site_eq_ord,site_eq_ord,h]
  have hr (i : Fin b) : rankSite u i = rankSite v i := by
    have a := congrArg Fin.val (congrFun e (pairIndex hb i 0))
    rw [site_pair,site_pair] at a
    exact Fin.ext (by omega)
  apply (label b).injective
  apply Subtype.ext
  rw [← image_orderEmbOfFin_univ _ (label b u).property,
      ← image_orderEmbOfFin_univ _ (label b v).property]
  exact image_congr (fun i _ => hr i)

theorem W_initial (hb : 2*b ≤ n) (v : Fin b.centralBinom) (hB : b ≤ B n) :
    initial (W n b hb v) := by
  constructor
  · intro k hk
    exact le_of_not_gt fun h => mem_compl.mp hk (full hb v k (by omega))
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  unfold site
  split_ifs <;> dsimp <;> omega

def window (n : ℕ) : WindowWords n :=
  fun b => ⟨W n b.val (mem_filter.mp b.property).2.1, W_injective _⟩

theorem window_initial (n : ℕ) (b : ↥(centralWindow n))
    (v : Fin b.val.centralBinom) : initial (window n b v) := by
  apply W_initial
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  linarith [(le_abs_self _).trans (mem_filter.mp b.property).2.2]

end XXZ.Step61.Fixed.Input
