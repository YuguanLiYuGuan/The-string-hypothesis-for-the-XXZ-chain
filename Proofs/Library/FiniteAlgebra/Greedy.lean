import XXZ.PhaseThreeCost
import XXZ.PhaseThreeBridge

/-! At one full-rank specialization, retain a product if it is not
spanned by cheaper products. The inversion relation excludes squares.
The decision is made among all lists, not just among subsets. -/
open Matrix Finset
noncomputable section
namespace XXZ.Step37.Reduce.Greedy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L i : ℕ} {B : ℕ → Matrix ι ι ℂ} {x : ℂ}

def Valid (L : ℕ) (l : List ℕ) := ∀ i ∈ l, i ≤ L

def word (B : ℕ → Matrix ι ι ℂ) (l : List ℕ) := (l.map B).prod

@[simp] theorem word_cons (l : List ℕ) : word B (i::l) = B i * word B l := by
  simp [word]

@[simp] theorem valid_cons {l : List ℕ} :
    Valid L (i :: l) ↔ i ≤ L ∧ Valid L l := by simp [Valid]

def below (L : ℕ) (B : ℕ → Matrix ι ι ℂ) (d : ℕ) :=
  Submodule.span ℂ {P | ∃ l, Valid L l ∧ cost L l < d ∧ P = word B l}

def Keep (L : ℕ) (B : ℕ → Matrix ι ι ℂ) (l : List ℕ) :=
  word B l ∉ below L B (cost L l)

def good (L : ℕ) (B : ℕ → Matrix ι ι ℂ) := by
  classical
  exact ((range L).powerset.filter fun s => Keep L B (indices s))

theorem mem_good (s : Finset ℕ) :
    s ∈ good L B ↔ s ⊆ range L ∧ Keep L B (indices s) := by
  classical
  simp [good]

theorem cheaper {l : List ℕ} (B : ℕ → Matrix ι ι ℂ) {d : ℕ}
    (h : Valid L l) (hd : cost L l < d) : word B l ∈ below L B d :=
  Submodule.subset_span ⟨l,h,hd,rfl⟩

theorem mul_below {P : Matrix ι ι ℂ} {d e : ℕ} (hi : i ≤ L)
    (h : P ∈ below L B d) (he : score L i + d ≤ e) :
    B i * P ∈ below L B e := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,hd,rfl⟩ := hx
    rw [← word_cons]
    exact cheaper B (valid_cons.mpr ⟨hi,hl⟩) (by rw [cost_cons];omega)
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add];exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [Matrix.mul_smul];exact Submodule.smul_mem _ _ ha

structure Rules (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) : Prop where
  inv : IsInversion L x B
  first : ∃ c : ℂ, B 0 = c • (1 : Matrix ι ι ℂ)
  last : ∃ c : ℂ, B L = c • (1 : Matrix ι ι ℂ)
  comm : ∀ i, i ≤ L → ∀ j, j ≤ L → Commute (B i) (B j)

namespace Rules

variable (R : Rules L x B)
include R

theorem perm {l r : List ℕ} (h : Valid L l) (hp : l.Perm r) : word B l = word B r := by
  apply (hp.map B).prod_eq'
  rw [List.pairwise_map]
  exact List.pairwise_of_forall_mem_list fun i hi j hj => R.comm i (h _ hi) j (h _ hj)

theorem keep_perm {l r : List ℕ} (h : Valid L l) (hp : l.Perm r) : Keep L B l ↔ Keep L B r := by
  rw [Keep,Keep,R.perm h hp,cost,cost,(hp.map (score L)).sum_eq]

theorem interior {l : List ℕ} (h : Valid L l) (hk : Keep L B l) (i : ℕ) (hi : i ∈ l) :
    1 ≤ i ∧ i < L := by
  have hp := List.perm_cons_erase hi
  have ht : Valid L (l.erase i) := fun j hj => h _ (List.mem_of_mem_erase hj)
  by_contra! he
  have hiL := h i hi
  have hh : ∃ c : ℂ, B i = c • (1 : Matrix ι ι ℂ) := by
    rcases show i = 0 ∨ i = L by omega with h0|hl
    · rw [h0];exact R.first
    · rw [hl];exact R.last
  obtain ⟨c,hc⟩ := hh
  apply (R.keep_perm h hp).mp hk
  rw [word_cons,hc,Matrix.smul_mul,one_mul]
  exact Submodule.smul_mem _ _ (cheaper B ht (by rw [cost_cons]; have := score_pos L i;omega))

theorem squarefree {l : List ℕ} (h : Valid L l) (hk : Keep L B l) : l.Nodup := by
  by_contra hn
  obtain ⟨j,t,hp⟩ := duplicate hn
  have hj := (R.interior h hk j (hp.mem_iff.mpr (by simp))).2
  have ht : Valid L t := fun i hi => h _ (hp.mem_iff.mpr (by simp [hi]))
  apply (R.keep_perm h hp).mp hk
  rw [word_cons,word_cons,← mul_assoc]
  apply R.inv.square_mem hj
  · apply cheaper B ht
    rw [cost_cons,cost_cons]
    have := score_pos L j
    omega
  intro i k hi hk hs hne
  rw [mul_assoc,← word_cons,← word_cons]
  apply cheaper B (valid_cons.mpr ⟨hi,valid_cons.mpr ⟨hk,ht⟩⟩)
  simp only [cost_cons]
  have := score_lt hj hi hk hs hne
  omega

theorem erase_good {s : Finset ℕ} (hs : s ∈ good L B) {i : ℕ} (hi : i ∈ s) :
    s.erase i ∈ good L B := by
  obtain ⟨hu,hk⟩ := (mem_good _).mp hs
  refine (mem_good _).mpr ⟨(erase_subset _ _).trans hu,?_⟩
  have hv : Valid L (indices s) := fun i hi => (mem_range.mp (hu ((mem_indices _ _).mp hi))).le
  have hp : (indices s).Perm (i :: indices (s.erase i)) := by
    apply List.perm_ext_iff_of_nodup (s.sort_nodup _)
      (List.nodup_cons.mpr ⟨by simp,(s.erase i).sort_nodup _⟩) |>.mpr
    intro j
    simp only [List.mem_cons]
    by_cases hj : j = i <;> simp [hj,hi]
  intro hb
  apply (R.keep_perm hv hp).mp hk
  rw [word_cons,cost_cons]
  exact mul_below (mem_range.mp (hu hi)).le hb le_rfl

end Rules

end XXZ.Step37.Reduce.Greedy

