import StringsIX.QtmCloseFusion

/-! Expand a spin m/2 at each site into m labelled spins, ordered
from the lowest to the highest shift. Restriction to the symmetric
space keeps one coordinate per possible number of down spins. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)

abbrev Points := Σ j, Fin (m j)
abbrev Config := ∀ j, Fin (m j+1)
abbrev Vector := Config m → ℂ

def sites (j : J) : List (Points m) :=
  List.ofFn (fun i : Fin (m j) => ⟨j,i⟩)

def blocks (a : List J) := a.flatMap (sites m)
def total (a : List J) := (a.map m).sum

theorem sites_length (j : J) : (sites m j).length = m j := by simp [sites]

theorem sites_nodup (j : J) : (sites m j).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i k h
  simpa using h

theorem sites_mem (j : J) (k : Fin (m j)) : (⟨j,k⟩ : Points m) ∈ sites m j :=
  List.mem_ofFn.mpr ⟨k,rfl⟩

theorem site_of_mem {i : Points m} {j : J} (h : i ∈ sites m j) : i.1 = j := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
  rfl

theorem blocks_cons (j : J) (a : List J) : blocks m (j::a) = sites m j ++ blocks m a := rfl

theorem blocks_length (a : List J) : (blocks m a).length = total m a := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rw [blocks_cons,List.length_append,sites_length,ih]
    rfl

theorem blocks_nodup {a : List J} (ha : a.Nodup) : (blocks m a).Nodup := by
  induction a with
  | nil => exact List.nodup_nil
  | cons j a ih =>
    obtain ⟨hj,ha⟩ := List.nodup_cons.mp ha
    rw [blocks_cons]
    refine List.nodup_append'.mpr ⟨sites_nodup m j,ih ha,?_⟩
    intro i hi hi'
    obtain ⟨k,hk,hik⟩ := List.mem_flatMap.mp hi'
    have e := (site_of_mem m hi).symm.trans (site_of_mem m hik)
    exact hj (e.symm ▸ hk)

theorem blocks_mem {a : List J} (ha : ∀ j, j ∈ a) (i : Points m) : i ∈ blocks m a :=
  List.mem_flatMap.mpr ⟨i.1,ha _,sites_mem m i.1 i.2⟩

def coords (x : Points m → Bool) : Config m := fun j =>
  ⟨down (sites m j) x, Nat.lt_succ_of_le (by rw [←sites_length m j]; exact down_le _ _)⟩

def unpack (x : Config m) (i : Points m) := decide (i.2.val < (x i.1).val)

theorem count_prefix (d k : ℕ) (hk : k ≤ d) :
    ∑ i : Fin d, (decide (i.val < k)).toNat = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (decide (i < k)).toNat)]
  have h : {i ∈ range d | i < k} = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have he (i : ℕ) : (decide (i < k)).toNat = if i < k then 1 else 0 := by
    by_cases hi : i < k <;> simp [hi]
  simp only [he,← Finset.sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]

theorem coords_unpack (x : Config m) : coords m (unpack m x) = x := by
  funext j
  apply Fin.ext
  change down (sites m j) (unpack m x) = (x j).val
  rw [down,sites,List.map_ofFn,Fin.sum_ofFn]
  exact count_prefix (m j) (x j).val (Nat.le_of_lt_succ (x j).isLt)

def lift (w : Vector m) : SpinAmplitudes (Points m) := fun x => w (coords m x)

theorem lift_unpack (w : Vector m) (x : Config m) : lift m w (unpack m x) = w x := by
  rw [lift,coords_unpack]

theorem lift_injective : Injective (lift m) := by
  intro v w h
  funext x
  rw [←lift_unpack m v x,←lift_unpack m w x,h]

theorem lift_smul (w : Vector m) (z : ℂ) : lift m (z • w) = z • lift m w := rfl

theorem coords_update [DecidableEq J] {j : J} {x y : Points m → Bool}
    (h : Outside (sites m j) x y) :
    update (coords m x) j (coords m y j) = coords m y := by
  funext i
  by_cases he : i = j
  · subst i
    rw [update_self]
  rw [update_of_ne he]
  apply Fin.ext
  change down (sites m i) x = down (sites m i) y
  unfold down
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hki : k ∉ sites m j :=
    fun hj => he ((site_of_mem m hk).symm.trans (site_of_mem m hj))
  rw [h k hki]

def number (a : List J) (x : Config m) := (a.map fun j => (x j).val).sum

theorem down_combine (a : List J) (x : Points m → Bool) :
    down (blocks m a) x = number m a (coords m x) := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rw [blocks_cons,show down (sites m j ++ blocks m a) x =
        down (sites m j) x + down (blocks m a) x by simp [down],ih]
    rfl

theorem count_unpacked (a : List J) (x : Config m) :
    spinCount true (blocks m a) (unpack m x) = number m a x := by
  rw [←down_count,down_combine,coords_unpack]

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.blocks_nodup
#print axioms XXZ.StringsIX.QtmClose.Expansion.coords_unpack
#print axioms XXZ.StringsIX.QtmClose.Expansion.coords_update
#print axioms XXZ.StringsIX.QtmClose.Expansion.count_unpacked
end XXZ.StringsIX.QtmClose
end
