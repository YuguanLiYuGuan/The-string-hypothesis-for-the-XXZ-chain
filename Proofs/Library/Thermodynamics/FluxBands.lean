import XXZ.PhaseFourFluxLayout

/-! Evaluation by the retained members. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ}


def interaction (α : ℝ) (j : ℕ) (r t : DetRow) (i l : ℕ) (x y : ℝ) :=
  let K := fun θ => cut j θ (t.member α l) (x,y)
  (K (r.member α i + 2*(π*α)) + K (r.member α i - 2*(π*α))) / 2 -
    K (r.endpoint α + π*α) - K (r.endpoint α - π*α)

theorem eval_interaction (α : ℝ) (i j : ℕ) (r t : DetRow) (u v : ℕ) :
    (∑ x ∈ S i, ∑ y ∈ T i, interaction α j r t u v x y)/(n i:ℝ)^2 =
      let K := fun θ => mean2 n S T (cut j θ (t.member α v)) i
      (K (r.member α u + 2*(π*α)) + K (r.member α u - 2*(π*α))) / 2 -
        K (r.endpoint α + π*α) - K (r.endpoint α - π*α) := by
  simp only [interaction, mean2,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  ring

namespace Layout
variable (r : Layout c k R Z)

theorem raw (α : ℝ) (j : ℕ) :
    c.value (r.A α j) (r.shift α j) =
      (∑ i, 2*(N:ℝ)*logAt (r.start α i) (r.x i)) +
       ∑ i, ∑ h, interaction α j (R (r.row i)) (R (r.row h)) (c.rank i) (c.rank h) (r.x i) (r.x h) := by
  rw [Window.Chain.value,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.A_head]
  simp only [A,field,shift,if_true,if_false,Bool.false_eq_true,interaction,angle,start,
    Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  ring

theorem single (α : ℝ) (hN : 0 < N) :
    (∑ i, 2*(N:ℝ)*logAt (r.start α i) (r.x i))/(N:ℝ)^2 =
      ∑ u ∈ Finset.range k, 2*(R u).len*((∑ x ∈ Z u, logAt ((R u).endpoint α) x)/(N:ℝ)) := by
  unfold start
  rw [r.sum (fun u _ x => 2*(N:ℝ)*logAt ((R u).endpoint α) x),Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  field_simp

theorem evaluate (α : ℝ) {i : ℕ} {W : Window (n i) q b p a} {d : W.Chain}
    (r : Layout d k R (fun t => Y t i)) (hi : 0 < n i) (j : ℕ) :
    d.value (r.A α j) (r.shift α j)/(n i:ℝ)^2 = empirical α k n R Y j i := by
  rw [r.raw,add_div,r.single α hi,r.double
    (fun u v l m x y => interaction α j (R u) (R v) l m x y)]
  unfold empirical functional
  apply congrArg (_ + ·)
  simp only [kernelSum,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  simpa only [Finset.sum_div] using
    (eval_interaction (n:=n) (S:=Y u) (T:=Y v) α i j (R u) (R v) l m)

end Layout

end XXZ.Step70.Volume.Slice
end

/-! Passing from rowwise sampling to all retained members. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ}


namespace Layout
variable (r : Layout c k R Z)
theorem mem (i : Fin q) : ∃ u < k, r.x i ∈ Z u := by
  classical
  by_contra! hm
  have h := r.sum fun _ _ x => if r.x i = x then (1:ℝ) else 0
  have hp : (0:ℝ) < ∑ t, if r.x i = r.x t then (1:ℝ) else 0 := by
    refine Finset.sum_pos' (fun t _ => by split <;> norm_num) ⟨i,Finset.mem_univ i,?_⟩
    simp
  rw [h] at hp
  exact hp.ne' (Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun x hx => if_neg (fun (he : r.x i = x) => hm u (Finset.mem_range.mp hu) (he.symm ▸ hx)))

theorem weighted (g : ℝ → ℝ) :
    (∑ i, g (r.x i)) =
      ∑ u ∈ Finset.range k, (R u).len * (∑ x ∈ Z u, g x) := by
  rw [r.sum fun _ _ x => g x]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Layout

variable {d : ℕ → ℕ} {X : ∀ i, Fin (d i) → ℝ}
def Indexed (n : ℕ → ℕ) (k : ℕ) (R : ℕ → DetRow) (Y : ℕ → ℕ → Finset ℝ)
    {d : ℕ → ℕ} (X : ∀ i, Fin (d i) → ℝ) (i : ℕ) : Prop :=
  ∃ (b p a : ℕ) (w : Window (n i) (d i) b p a) (c : w.Chain)
    (r : Layout c k R (fun j => Y j i)), r.x = X i

theorem Rows.centers (h : Rows l M C k n (ordinaryRow α) Y τ) (hk : 0 < k)
    (hr : ∀ᶠ i in atTop, Indexed n k (ordinaryRow α) Y X i) :
    Centers α k l M τ n X := by
  refine ⟨(h.row 0 hk).lower,(h.row 0 hk).ordered,fun u hu => (h.row u hu).bounded,
    h.dominated,?_,?_⟩
  · have hI : ∀ᶠ i in atTop, ∀ j ∈ Finset.range k, ∀ x ∈ Y j i, x ∈ Icc l M :=
      (Finset.range k).finite_toSet.eventually_all.mpr
        (fun j hj => (h.row j (Finset.mem_range.mp hj)).inside)
    filter_upwards [hr,hI] with i hi hu t
    obtain ⟨_,_,_,_,_,r,he⟩ := hi
    obtain ⟨v,hv,hm⟩ := r.mem t
    rw [←he]
    exact hu v (Finset.mem_range.mpr hv) _ hm
  intro g
  have ht := tendsto_finsetSum (Finset.range k) fun j hj =>
    ((h.row j (Finset.mem_range.mp hj)).weak g).const_mul ((ordinaryRow α j).len:ℝ)
  refine ht.congr' ?_
  filter_upwards [hr] with i hi
  obtain ⟨_,_,_,_,_,r,he⟩ := hi
  simp only [←he,r.weighted,Finset.sum_div,mul_div_assoc]


end XXZ.Step70.Volume.Slice
end

/-! The three empirical kernel evaluations needed in the string
recursion. Cancellation of the two bulk potentials is exact on each
row, even though each separately can be large. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ}


open Step68.Shift
namespace Layout
variable (r : Layout c k R Z)
def phase (α : ℝ) (i : Fin q) (e : Bool) :=
  if e then r.angle α i + π*α else r.angle α i - π*α

def eval (α : ℝ) (j : ℕ) (i : Fin q) (e : Bool) :=
  2*N*logAt (r.phase α i e) (r.x i) -
    r.field α j i (r.angle α i) - r.shift α j i e

theorem at_start (α : ℝ) (j : ℕ) (i : Fin q) (hi : c.rank i = 0) :
    r.eval α j i false = r.A α j i := by
  have hx : r.angle α i = r.start α i + π*α := by
    rw [angle,start,DetRow.member,DetRow.endpoint,hi]; push_cast; ring
  simp only [eval,A,phase,shift,ite_false,Bool.false_eq_true,hx,add_sub_cancel_right]
  rw [show r.start α i + π*α-2*(π*α)=r.start α i-π*α by ring]

theorem at_link (α : ℝ) (j : ℕ) (i t : Fin q)
    (hi : c.rank t + 1 = c.rank i) (hu : c.head t = c.head i) :
    r.eval α j i false = r.eval α j t true := by
  have hh : r.row i = r.row t := by rw [←r.headRow i,←hu,r.headRow]
  have hy : r.x i = r.x t := by rw [←r.headReal i,←hu,r.headReal]
  have hx : r.angle α i = r.angle α t + 2*(π*α) := by
    rw [angle,angle,hh,DetRow.member,DetRow.member,←hi]; push_cast; ring
  simp only [eval,phase,shift,field,ite_false,ite_true,Bool.false_eq_true,hx,hy,add_sub_cancel_right]
  rw [show r.angle α t + 2*(π*α)-π*α=r.angle α t+π*α by ring]
  ring

def adjacent (r : Layout c k R Z) (i t : Fin q) : Prop :=
  ∃ j, w.order (.inl (.inl j)) = (t,true) ∧ w.order (.inl (.inr j)) = (i,false)

theorem head_eq (i t : Fin q) (h : r.adjacent i t) (hi : c.rank t + 1 = c.rank i) :
    c.head t = c.head i := by
  obtain ⟨j,hj,hk⟩ := h
  obtain ⟨v,a,_,hv,ha,hb⟩ := c.link i (by omega)
  have : a = j := by simpa using w.order.injective (hb.trans hk.symm)
  subst a
  have : v = t := by simpa using ha.symm.trans hj
  exact this ▸ hv

structure At (r : Layout c k R Z) (α : ℝ) (j : ℕ) (ε : ℝ) : Prop where
  height : ∀ i e, 2*N*|log ‖y w.η (w.v i) e‖ - logAt (r.phase α i e) (r.x i)| ≤ ε/3
  diag : ∀ i, |w.originLog i - r.field α j i (r.angle α i)| ≤ ε/3
  move : ∀ i e, |w.shiftLog w.cost i e - r.shift α j i e| ≤ ε/3

variable {r}
theorem At.phase_bound {j : ℕ} {ε : ℝ} (h : r.At α j ε) (i : Fin q) (e : Bool) :
    |w.phaseLog w.cost i e - r.eval α j i e| ≤ ε := by
  have hh := h.height i e
  rw [←abs_of_nonneg (show 0 ≤ 2*(N:ℝ) by positivity),←abs_mul,abs_le] at hh
  rw [Window.phaseLog,eval,abs_le]
  constructor <;> linarith only [hh,abs_le.mp (h.diag i),abs_le.mp (h.move i e)]

structure Omitted (r : Layout c k R Z) (U D : Fin q → ℝ) (ε : ℝ) : Prop where
  first : ∀ i, c.rank i = 0 → |w.tailLog i false-D i| ≤ ε
  other : ∀ i t, c.rank t + 1 = c.rank i → r.adjacent i t →
    |w.tailLog t true-U i| ≤ ε ∧ |w.tailLog i false-U t| ≤ ε

theorem At.control {j : ℕ} {ε : ℝ} {U D : Fin q → ℝ}
    (h : r.At α j ε) (ht : r.Omitted U D ε) :
    c.Control (r.A α j) U D ε := by
  refine ⟨fun i hi => ⟨by simpa only [r.at_start α j i hi] using h.phase_bound i false,
    ht.first i hi⟩,fun i t d hi hh hk => ⟨?_,ht.other i t hi ⟨d,hh,hk⟩⟩⟩
  have hx := h.phase_bound i false
  rw [r.at_link α j i t hi (r.head_eq i t ⟨d,hh,hk⟩ hi)] at hx
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp (h.phase_bound t true)]

end Layout

end XXZ.Step70.Volume.Slice
end

